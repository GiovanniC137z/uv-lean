import UV.GeneralQED
import UV.SchwingerParameterIntegral
import UV.DepthAsymptotics

/-! The two soft transfers share the hard radial integration variable.
Use the geometric mean as a common scale. -/

noncomputable section
namespace UV.TransferLog
open Real MeasureTheory Set

theorem envelope {γ : ℝ} (hg : 2 < γ) :
    IntegrableOn (fun y : ℝ => 2*y / (1+y)^(2*γ)) (Ioi 0) := by
  have hi := (shifted_rpow_Ioi_integrable (γ:=2*γ-1) (by linarith)
    (show (0:ℝ)<1 from zero_lt_one)).const_mul 2
  refine hi.mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change 0<y at hy
  rw [Real.norm_of_nonneg (by positivity),show -(2*γ-1)=1-(2*γ) by ring,
    Real.rpow_sub (by positivity), Real.rpow_one,add_comm y,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem mixed {γ a b : ℝ} (hg : 2 < γ) (ha : 0≤a) (hb : 0≤b) :
    let mass := a*b*(∫ t in Ioi (0:ℝ),1/((1+a*√t)^γ*(1+b*√t)^γ))
    (0<a*b → 0<mass) ∧ mass ≤ ∫ y in Ioi (0:ℝ),2*y/(1+y)^(2*γ) := by
  dsimp only
  rcases (mul_nonneg ha hb).eq_or_lt with he|hp
  · rw [←he,zero_mul]
    refine ⟨fun h => (lt_irrefl _ h).elim,?_⟩
    exact setIntegral_nonneg measurableSet_Ioi (fun y hy => by change 0<y at hy;positivity)
  let s := √(a*b)
  have hs : 0<s := Real.sqrt_pos.mpr hp
  have hq : s^2=a*b := Real.sq_sqrt hp.le
  let F := fun t : ℝ => 1/((1+a*√t)^γ*(1+b*√t)^γ)
  have he := radial_integral_scale (-2) hs (fun r => 2*F (r^2))
  norm_num [hq] at he
  rw [← integral_square_substitution]
  have eq (r : ℝ) : 2*r*F (r^2)=r*(2*F (r^2)) := by ring
  change (0<a*b → 0<a*b*(∫ r in Ioi (0:ℝ),2*r*F (r^2))) ∧ a*b*(∫ r in Ioi (0:ℝ),2*r*F (r^2)) ≤ _
  simp_rw [eq]
  rw [he]
  have hm (y : ℝ) (hy : 0<y) :
      y*(2*F ((s⁻¹*y)^2)) ≤ 2*y/(1+y)^(2*γ) := by
    unfold F
    rw [sqrt_sq (by positivity),←Real.mul_rpow (by positivity) (by positivity),Real.rpow_mul (by positivity : (0:ℝ)≤1+y),Real.rpow_two]
    have ht : 2*s≤a+b := by nlinarith [sq_nonneg (a-b)]
    have hv : (1+y)^2≤(1+a*(s⁻¹*y))*(1+b*(s⁻¹*y)) := by
      apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hs)).mp
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right ht (by positivity : 0≤s*y),
        congrArg (fun x => x*y^2) hq]
    rw [mul_one_div,←mul_div_assoc,mul_comm y]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow (by positivity) hv (by linarith))
  have hi := envelope hg
  have hint : IntegrableOn (fun y => y*(2*F ((s⁻¹*y)^2))) (Ioi (0:ℝ)) := by
    refine hi.mono' (by apply Measurable.aestronglyMeasurable; unfold F; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    change 0<y at hy
    rw [Real.norm_of_nonneg (by unfold F;positivity)]
    exact hm y hy
  refine ⟨fun _ => ?_, integral_mono_ae hint hi ((ae_restrict_mem measurableSet_Ioi).mono fun _ h => hm _ h)⟩
  apply (integral_pos_iff_support_of_nonneg_ae _ hint).mpr
  · have hsub : Ioo (0:ℝ) 1 ⊆ Function.support (fun y => y*(2*F ((s⁻¹*y)^2))) := by
      intro y hy
      have : 0<y := hy.1
      change y*(2*F ((s⁻¹*y)^2)) ≠ 0
      unfold F
      positivity
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr Ioo_subset_Ioi_self,Real.volume_Ioo]
    norm_num
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change 0<y at hy
  change 0≤y*(2*F ((s⁻¹*y)^2))
  unfold F
  positivity

end UV.TransferLog
