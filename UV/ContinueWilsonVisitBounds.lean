import UV.ContinueWilsonVisitInterval

/-! Uniform soft and hard bounds for the normal-interval multiplier at
every positive depth, with constants independent of depth and momentum. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace UV

theorem wilson_visit_range {L z : ℝ} (hL : 0<L) (hz : 0≤z) :
    exp (-(L*z)) ≤ wilsonVisitMultiplier L z ∧ wilsonVisitMultiplier L z ≤ 1 := by
  let w := fun t : ℝ => (2/L)*(1-t/L)
  have hw : Continuous w := continuous_const.mul (continuous_const.sub (continuous_id.div_const L))
  have hw0 {t : ℝ} (ht : t ∈ Icc 0 L) : 0 ≤ w t :=
    mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one hL).mpr ht.2))
  have hnorm : (∫ t in (0:ℝ)..L, w t) = 1 := by
    have h := (wilson_visit_triangle hL 0).symm.trans (wilson_visit_zero L hL)
    simpa only [w,neg_zero,zero_mul,exp_zero,one_mul] using h
  have hrep : wilsonVisitMultiplier L z = ∫ t in (0:ℝ)..L, exp (-z*t)*w t := by
    simpa only [w,mul_assoc] using wilson_visit_triangle hL z
  have hf : Continuous (fun t : ℝ => exp (-z*t)*w t) := (continuous_const.mul continuous_id |>.rexp).mul hw
  rw [hrep]
  constructor
  · calc
      _ = ∫ t in (0:ℝ)..L, exp (-(L*z))*w t := by rw [intervalIntegral.integral_const_mul,hnorm,mul_one]
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on hL.le ((continuous_const.mul hw).intervalIntegrable _ _) (hf.intervalIntegrable _ _)
        intro t ht
        exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right ht.2 hz])) (hw0 ht)
  · rw [←hnorm]
    apply intervalIntegral.integral_mono_on hL.le (hf.intervalIntegrable _ _) (hw.intervalIntegrable _ _)
    intro t ht
    exact mul_le_of_le_one_left (hw0 ht) (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) ht.1))

/-- In particular the shared-depth covariance carries one inverse power
of 1+Lz per photon. Both bounds apply down to zero transferred momentum. -/
theorem wilson_visit_reciprocal_bounds {L z : ℝ} (hL : 0<L) (hz : 0≤z) :
    exp (-2)/(1+L*z) ≤ wilsonVisitMultiplier L z ∧ wilsonVisitMultiplier L z ≤ 3/(1+L*z) := by
  let x := L*z
  have hx : 0≤x := mul_nonneg hL.le hz
  have hx1 : 0<1+x := by linarith
  have he := wilson_visit_range hL hz
  change exp (-2)/(1+x) ≤ _ ∧ _ ≤ 3/(1+x)
  by_cases hsmall : x ≤ 2
  · exact ⟨(div_le_self (exp_pos _).le (by linarith)).trans ((exp_le_exp.mpr (neg_le_neg hsmall)).trans he.1),
      he.2.trans ((le_div_iff₀ hx1).mpr (by linarith))⟩
  have hbig : 2 < x := lt_of_not_ge hsmall
  have hx' : 0<x := by linarith
  have hz' : 0<z := (mul_pos_iff_of_pos_left hL).mp hx'
  rw [wilson_visit_closed_form hL hz']
  change exp (-2)/(1+x) ≤ 2*(x-1+exp (-x))/x^2 ∧ 2*(x-1+exp (-x))/x^2 ≤ 3/(1+x)
  have he1 : exp (-x) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have ha : exp (-2:ℝ) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  constructor
  · calc
      _ ≤ 1/x := (div_le_div_of_nonneg_right ha hx1.le).trans (one_div_le_one_div_of_le hx' (by linarith))
      _ ≤ _ := by
        rw [div_le_div_iff₀ hx' (sq_pos_of_pos hx')]
        nlinarith [mul_nonneg (show 0 ≤ x-2 by linarith) hx,mul_nonneg (exp_pos (-x)).le hx]
  · calc
      _ ≤ 2/x := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hx') hx']
        nlinarith [mul_le_mul_of_nonneg_right he1 hx]
      _ ≤ _ := (div_le_div_iff₀ hx' hx1).mpr (by linarith)

/-- Approaching zero depth at fixed positive z preserves the unit
boundary multiplier of the zero interval for the visit covariance. -/
theorem wilson_visit_tip_limit {z : ℝ} (hz : 0≤z) :
    Tendsto (fun L => wilsonVisitMultiplier L z) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have h : Tendsto (fun L : ℝ => exp (-(L*z))) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun L : ℝ => exp (-(L*z))) := (continuous_id.mul continuous_const).neg.rexp
    simpa only [zero_mul,neg_zero,exp_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    (Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ L in 𝓝[>] (0:ℝ), 0 < L) fun _ hL => (wilson_visit_range hL hz).1)
    (Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ L in 𝓝[>] (0:ℝ), 0 < L) fun _ hL => (wilson_visit_range hL hz).2)

end UV
