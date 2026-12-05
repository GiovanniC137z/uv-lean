import UV.HarmonicExitResolvent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Integration by parts in the shifted squared mass. Continuity at
the heavy threshold removes the boundary terms there. -/
noncomputable section
namespace UV.HarmonicExit
open MeasureTheory Set Real
open scoped Interval

def closedCut (a U : ℝ) (loss : ℝ → ℝ) := ∫ v in 0..U, weight a v * loss v

theorem weight_continuous {a : ℝ} (ha : 0<a) : Continuous (weight a) := by
  have rep : weight a = fun v => a^2/(max a v)^2 := by
    funext v
    by_cases h : v≤a
    · simp [weight,h,ha.ne']
    · simp [weight,h,max_eq_right (le_of_not_ge h)]
  rw [rep]; exact continuous_const.div ((continuous_const.max continuous_id).pow 2)
    (fun v => pow_ne_zero 2 (ha.trans_le (le_max_left a v)).ne')

/-- The mass-derivative representation applies to either channel.
The loss may change sign or have an integrable endpoint singularity. -/
theorem cut_identity {a U : ℝ} (ha : 0<a) (hU : 0<U) {C loss : ℝ → ℝ}
    (hc : ContinuousOn C (Icc 0 U)) (h0 : C U=0)
    (hd : ∀ v∈Ioo 0 U, HasDerivAt (fun t => -C t) (loss v) v)
    (hi : IntervalIntegrable loss volume 0 U) :
    closedCut a U loss = C 0 - (if a<U then ∫ v in a..U,exitDensity a v*C v else 0) := by
  have weighted := hi.continuousOn_mul (weight_continuous ha).continuousOn
  unfold closedCut
  by_cases split : a<U
  · rw [if_pos split]
    have left : uIcc 0 a ⊆ uIcc 0 U := by simpa [uIcc_of_le ha.le,uIcc_of_le hU.le] using Icc_subset_Icc le_rfl split.le
    have right : uIcc a U ⊆ uIcc 0 U := by simpa [uIcc_of_le split.le,uIcc_of_le hU.le] using Icc_subset_Icc ha.le le_rfl
    have low := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le
      (hc.neg.mono (Icc_subset_Icc le_rfl split.le))
      (fun x hx => hd x ⟨hx.1,hx.2.trans split⟩) (hi.mono_set left)
    have eqL : (∫ v in 0..a,weight a v*loss v)=∫ v in 0..a,loss v := by
      apply intervalIntegral.integral_congr; rw [uIcc_of_le ha.le]; intro v hv; simp [weight,hv.2]
    have eqH : (∫ v in a..U,weight a v*loss v)=∫ v in a..U,(a^2/v^2)*loss v := by
      apply intervalIntegral.integral_congr; rw [uIcc_of_le split.le]; intro v hv
      rcases eq_or_lt_of_le hv.1 with rfl|lt
      · simp [weight,ha.ne']
      · simp [weight,not_le.mpr lt]
    have wcont : ContinuousOn (fun v : ℝ => a^2/v^2) (uIcc a U) := by
      rw [uIcc_of_le split.le]; exact continuousOn_const.div (continuous_id.pow 2).continuousOn
        (fun x h => by have := ha.trans_le h.1; positivity)
    have wder (v : ℝ) (hv : v∈Ioo (min a U) (max a U)) :
        HasDerivAt (fun t : ℝ => a^2/t^2) (-exitDensity a v) v := by
      rw [min_eq_left split.le,max_eq_right split.le] at hv
      have p := ha.trans hv.1
      convert (hasDerivAt_const v (a^2)).div ((hasDerivAt_id v).pow 2) (by dsimp; positivity) using 1
      dsimp [exitDensity]; field_simp; ring
    have ec : ContinuousOn (fun v => -exitDensity a v) (uIcc a U) := by
      rw [uIcc_of_le split.le]; apply ContinuousOn.neg
      exact continuousOn_const.div (continuous_id.pow 3).continuousOn
        (fun x h => by have := ha.trans_le h.1; positivity)
    have high := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt wcont
      (hc.neg.mono (by rw [uIcc_of_le split.le]; exact Icc_subset_Icc ha.le le_rfl)) wder
      (fun x hx => hd x (by rw [min_eq_left split.le,max_eq_right split.le] at hx; exact ⟨ha.trans hx.1,hx.2⟩))
      ec.intervalIntegrable (hi.mono_set right)
    simp only [h0,neg_zero,mul_zero,neg_mul_neg] at high
    rw [←intervalIntegral.integral_add_adjacent_intervals (weighted.mono_set left) (weighted.mono_set right),eqL,eqH,low,high]
    field_simp; ring
  · have ua := le_of_not_gt split
    rw [if_neg split,sub_zero]
    calc _ = ∫ v in 0..U,loss v := by
           apply intervalIntegral.integral_congr; rw [uIcc_of_le hU.le]; intro v h; simp [weight,h.2.trans ua]
         _ = _ := by simpa [h0] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hU.le hc.neg hd hi

theorem strict_heavy_loss {a U : ℝ} (ha : 0<a) (h : a<U) {C : ℝ → ℝ}
    (hc : ContinuousOn C (Icc a U)) (pos : ∀ v∈Ioo a U, 0<C v) :
    0<∫ v in a..U,exitDensity a v*C v := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on _ _ h
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h.le]
    exact (continuousOn_const.div (continuous_id.pow 3).continuousOn
      (fun x hx => by have := ha.trans_le hx.1; positivity)).mul hc
  · intro x hx
    exact mul_pos (by unfold exitDensity; have := ha.trans hx.1; positivity) (pos _ hx)

end UV.HarmonicExit
