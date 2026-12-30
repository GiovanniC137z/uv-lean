import UV.ContinueFiveBallPortal
import UV.ContinueFiveBallPortalHeat

/-! The scalar transverse response uses the orbital pair and the direct
quadratic contact at the same momentum and duration. -/
noncomputable section
open Real Set Filter MeasureTheory UV.SectorPlane
open scoped Topology RealInnerProductSpace
namespace UV.SewnScalar

def g (x : ℝ) := ∫ u in (0:ℝ)..1, (1-2*u)^2 * exp (-x*(u*(1-u)))

@[fun_prop] theorem continuous_g : Continuous g := by
  unfold g
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  dsimp only [Function.uncurry]
  fun_prop

theorem contact (x : ℝ) : x*g x = 2*(1-portalSpinMark x) := by
  have eg : g x = portalSpinMark x - 4 * portalMark x := by
    unfold g portalSpinMark portalMark
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
    apply intervalIntegral.integral_congr
    intro u _
    ring
  rw [eg]
  by_cases hx : x = 0
  · simp [hx,portalSpinMark]
  have h := portal_mark_contact hx
  field_simp at h
  linarith

theorem positive (x : ℝ) : 0 < g x := by
  unfold g
  apply intervalIntegral.integral_pos
    zero_lt_one (by fun_prop)
  · exact fun _ _ => by positivity
  · exact ⟨0,by simp,by norm_num⟩

theorem mark_zero : g 0 = 1/3 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (f:=fun u => -(1-2*u)^3/6) (f':=fun u => (1-2*u)^2)
    (fun u _ => by
      convert (((((hasDerivAt_const u (1:ℝ)).sub
        ((hasDerivAt_id' u).const_mul 2)).pow 3).neg).div_const 6) using 1
      norm_num
      ring)
    (by apply Continuous.intervalIntegrable; fun_prop)
  norm_num [g] at h ⊢
  linarith

theorem bounded {x : ℝ} (hx : 0 ≤ x) : g x ≤ 1/3 ∧ x*g x ≤ 2 := by
  constructor
  · rw [← mark_zero]
    apply intervalIntegral.integral_mono_on zero_le_one (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro u hu
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hx) (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))))
        (sq_nonneg _)
  rw [contact]
  have h : 0 ≤ portalSpinMark x := intervalIntegral.integral_nonneg zero_le_one
    (fun _ _ => (exp_pos _).le)
  linarith

theorem mark_limit : Tendsto (fun x => x*g x) atTop (𝓝 2) := by
  have h : Tendsto portalSpinMark atTop (𝓝 0) := by
    unfold portalSpinMark
    simp_rw [intervalIntegral.integral_of_le zero_le_one,← setIntegral_congr_set Ioo_ae_eq_Ioc]
    conv_rhs => rw [← integral_zero (μ:=volume.restrict (Ioo (0:ℝ) 1)) (G:=ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence
      (F:=fun z v : ℝ => exp (-z*(v*(1-v)))) (f:=fun _ => (0:ℝ)) (fun _ => (1:ℝ))
      (.of_forall fun _ => (by fun_prop : Measurable _).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      filter_upwards [ae_restrict_mem (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with u hu
      rw [norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx)
        (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le))
    filter_upwards [ae_restrict_mem (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with u hu
    simp only [neg_mul]
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_mul_const (mul_pos hu.1 (sub_pos.mpr hu.2))))
  simp_rw [contact]
  simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub h).const_mul 2

end UV.SewnScalar
