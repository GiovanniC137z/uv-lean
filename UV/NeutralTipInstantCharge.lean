import UV.NeutralTipInstantForm
import UV.SeamResummedCubic

/-! The charged heat displacement in the instantaneous hopping form uses
the very same Gaussian, radial law and Maxwell variance as its tip expansion. -/
noncomputable section
namespace UV.NeutralTipCharge
open MeasureTheory MeasureTheory.Measure Set Real Filter UV.NeutralTipMaxwell UV.SeamResummed
open scoped ENNReal Topology
open private UV.NeutralTipCharge.density UV.NeutralTipCharge.heatMass UV.NeutralTipCharge.heatMass_pos from UV.NeutralTipChargeTail

private theorem heat_ratio {κ : ℝ} (hk : 0<κ) (f : HeatStepSpace→ℝ) :
    (∫ y,f y ∂heatStepLaw κ)=(∫ y,UV.NeutralTipCharge.density κ y*f y)/UV.NeutralTipCharge.heatMass κ := by
  rw [heatStepLaw,integral_withDensity_eq_integral_toReal_smul (by unfold UV.NeutralTipCharge.density; fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top),←integral_div]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  change (ENNReal.ofReal (UV.NeutralTipCharge.density κ y / UV.NeutralTipCharge.heatMass κ)).toReal • f y = _
  rw [ENNReal.toReal_ofReal (div_nonneg (show 0≤UV.NeutralTipCharge.density κ y from (exp_pos _).le) (UV.NeutralTipCharge.heatMass_pos hk).le),smul_eq_mul]
  ring

/-- Normalized three-dimensional Gaussian scaling at positive depth. -/
theorem heat_step_dilation {κ r : ℝ} (hk : 0<κ) (hr : 0<r) (f : HeatStepSpace→ℝ) :
    (∫ z,f z ∂heatStepLaw (κ*r))=∫ y,f (sqrt r • y) ∂heatStepLaw κ := by
  let a := sqrt r
  have ha : 0<a := sqrt_pos.mpr hr
  have dens (x : HeatStepSpace) : UV.NeutralTipCharge.density (κ*r) (a • x)=UV.NeutralTipCharge.density κ x := by
    unfold UV.NeutralTipCharge.density
    rw [norm_smul,Real.norm_of_nonneg ha.le,mul_pow,show a^2=r from sq_sqrt hr.le]
    congr 1
    field_simp
  have mass := Measure.integral_comp_smul_of_nonneg (volume : Measure HeatStepSpace)
    (UV.NeutralTipCharge.density (κ*r)) a (hR:=ha.le)
  simp only [dens,smul_eq_mul] at mass
  have test := Measure.integral_comp_smul_of_nonneg (volume : Measure HeatStepSpace)
    (fun z => UV.NeutralTipCharge.density (κ*r) z*f z) a (hR:=ha.le)
  simp only [dens,smul_eq_mul] at test
  rw [heat_ratio (mul_pos hk hr),heat_ratio hk,test]
  change UV.NeutralTipCharge.heatMass κ=_*UV.NeutralTipCharge.heatMass (κ*r) at mass
  rw [mass,mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero _ ha.ne'))]

def physicalTipDensity (ψ : ℝ→ℂ) := (Ioc (0:ℝ) 1).indicator (fun r => ‖ψ r‖^2)

set_option maxHeartbeats 650000 in
theorem instantaneous_form_laplace {d κ : ℝ} (hd : 0<d) (hk : 0<κ) (ψ : ℝ→ℂ) (mψ : Measurable ψ)
    [IsProbabilityMeasure (quarticRadiusLaw (physicalTipDensity ψ))] (g e : ℝ) :
    instantaneousHoppingForm (fun _ => d) ((2*π/d)^3) κ e g ψ =
      g*∫ y,exp (-(e^2*cubicChord d y)) ∂(quarticRadiusLaw (physicalTipDensity ψ)).prod (heatStepLaw κ) := by
  let V := (2*π/d)^3
  let ρ := physicalTipDensity ψ
  let F := fun y : ℝ×HeatStepSpace => exp (-(e^2*cubicChord d y))
  have hV : 0<V := by dsimp [V]; positivity
  have mf : Measurable F := Real.measurable_exp.comp ((heat_chord_measurable hd hV).const_mul _).neg
  letI := heat_step_probability hk
  have hi : Integrable F ((quarticRadiusLaw ρ).prod (heatStepLaw κ)) := by
    apply Integrable.of_bound mf.aestronglyMeasurable 1 (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
    obtain ⟨_,_,nonneg,_,_,_⟩ := heat_chord_bounds hd
    exact neg_nonpos.mpr (mul_nonneg (sq_nonneg e) (nonneg _ _))
  have mρ : Measurable ρ := (mψ.norm.pow_const 2).indicator measurableSet_Ioc
  have nn (r : ℝ) : 0≤ρ r := by
    by_cases h : r∈Ioc (0:ℝ) 1 <;> simp [ρ,physicalTipDensity,h]
  change g*(∫ r in Ioc (0:ℝ) 1, _)=g*∫ y,F y ∂(quarticRadiusLaw ρ).prod (heatStepLaw κ)
  congr 1
  have mden : Measurable (fun r : ℝ => ENNReal.ofReal (r^4*ρ r)) := (measurable_id.pow_const 4 |>.mul mρ).ennreal_ofReal
  rw [integral_prod _ hi,quarticRadiusLaw,integral_withDensity_eq_integral_toReal_smul mden
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  let A := fun r => r^4*‖ψ r‖^2*∫ z,exp (-(e^2*variance (fun _ => d) V r z)/2) ∂heatStepLaw (κ*r)
  have eq (r : ℝ) : (ENNReal.ofReal (r^4*ρ r)).toReal • (∫ z,F (r,z) ∂heatStepLaw κ)=
      (Ioc (0:ℝ) 1).indicator A r := by
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (nn r)),smul_eq_mul]
    by_cases h : r∈Ioc (0:ℝ) 1
    · simp only [ρ,physicalTipDensity,indicator_of_mem h,A,F,cubicChord,Function.uncurry,heatChord,if_pos h]
      rw [heat_step_dilation hk h.1]
      apply congrArg ((r^4*‖ψ r‖^2)*·)
      apply integral_congr_ae
      refine .of_forall fun z => ?_
      apply congrArg Real.exp
      change -(e^2*(_/2:ℝ))=-(e^2*_)/2
      ring
    · simp [ρ,physicalTipDensity,h]
  simp_rw [eq]
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr (show Ioc (0:ℝ) 1⊆Ioi 0 from fun _ h => h.1)]

end UV.NeutralTipCharge
