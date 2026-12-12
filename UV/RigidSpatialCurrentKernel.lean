import UV.ContinueTwoBandFourier
import UV.ExponentialNaturalMoments
import UV.HeatMeasure

/-! Exact three-dimensional harmonic density of the rigid source on
the physical spatial slice of the selected carrier. -/
noncomputable section
namespace UV.RigidFinish
open UV.SectorPlane MeasureTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace

def poissonDensity (a:ℝ) (x:Spatial) := a/(π^2*(a^2+‖x‖^2)^2)

private theorem reciprocal {b:ℝ} (hb:0<b) :
    (∫ t:ℝ in Ioi 0,(t^3)⁻¹*exp (-b/t)) = 1/b^2 := by
  have h := integral_comp_rpow_Ioi (fun u:ℝ=>u^1*exp (-b*u)) (p:=-1) (by norm_num)
  rw [exponential_natural_moment_integral 1 hb] at h
  refine Eq.trans ?_ (h.trans (by norm_num))
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [smul_eq_mul,abs_neg,abs_one,one_mul,show (-1:ℝ)-1= -(2:ℝ) by norm_num,
    Real.rpow_neg (show 0≤t from le_of_lt ht),Real.rpow_two,Real.rpow_neg_one,pow_one,
    ←div_eq_mul_inv]
  ring

private theorem scale {a:ℝ} (ha:0<a) :
    (4*π*a^2)^(3/2:ℝ) = 8*π*sqrt π*a^3 := by
  have h : 4*π*a^2=(2*sqrt π*a)^2 := by rw [mul_pow,mul_pow,sq_sqrt pi_pos.le];ring
  rw [h,←Real.rpow_natCast (2*sqrt π*a) 2,←Real.rpow_mul (by positivity),
    show ((2:ℕ):ℝ)*(3/2:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  rw [mul_pow,mul_pow,show sqrt π^3=π*sqrt π by rw [pow_succ,sq_sqrt pi_pos.le]]
  ring

private theorem pointwise {a t :ℝ} (ha:0<a) (ht:0<t) (x:Spatial) :
    let b:=(a^2+‖x‖^2)/(4*a^2)
    oqedDensity 0 t * twoBandDisplacementDensity (sqrt (a^2*t)) x =
    (1/(16*π^2*a^3))*((t^3)⁻¹*exp (-b/t)) := by
  intro b
  have h : t^(3/2:ℝ)*t^(3/2:ℝ)=t^3 := by
    rw [←Real.rpow_add ht,show (3/2:ℝ)+3/2=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have e : -(1/(4*t)) + -((4*(a^2*t))⁻¹ * ‖x‖^2) = -b/t := by
    unfold b;field_simp;ring
  unfold oqedDensity oqedDensityCore twoBandDisplacementDensity
  rw [sq_sqrt (by positivity),←mul_assoc (4*π),Real.mul_rpow (by positivity) ht.le,scale ha,
    show -(3:ℝ)/2= -(3/2:ℝ) by ring,Real.rpow_neg ht.le]
  simp only [exp_zero,zero_pow (by decide : (2:ℕ)≠0),zero_mul,neg_zero,zero_sub]
  rw [←e,exp_add,←h]
  have hs := sqrt_pos.mpr pi_pos
  have hp := Real.rpow_pos_of_pos ht (3/2:ℝ)
  field_simp
  ring_nf
  rw [sq_sqrt pi_pos.le]

theorem poisson_mixture {a : ℝ} (ha : 0<a) (x:Spatial) :
    (∫ t,twoBandDisplacementDensity (sqrt t) x ∂oqedHeatMeasure a 0) = poissonDensity a x := by
  let b:=(a^2+‖x‖^2)/(4*a^2)
  have hb : 0<b := by unfold b;positivity
  have hm : Measurable (fun t=>twoBandDisplacementDensity (sqrt t) x) :=
    by unfold twoBandDisplacementDensity;fun_prop
  rw [oqedHeatMeasure,mul_zero,integral_map (by fun_prop) hm.aestronglyMeasurable,
    oqedMeasure,integral_withDensity_eq_integral_toReal_smul
      (oqedDensity_measurable 0).ennreal_ofReal (.of_forall fun _=>ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ t in Ioi (0:ℝ),(1/(16*π^2*a^3))*((t^3)⁻¹*exp (-b/t)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [ENNReal.toReal_ofReal (oqedDensity_nonneg 0 t (le_of_lt ht)),smul_eq_mul]
      exact pointwise ha ht x
    _ = _ := by
      rw [integral_const_mul,reciprocal hb,poissonDensity]
      unfold b
      field_simp
      ring

end UV.RigidFinish
