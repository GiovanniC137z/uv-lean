import UV.ExpandedRadialOperatorEnergy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Explicit smooth cutoffs for the singular radial interval. The
transition derivative is globally bounded and vanishes outside [0,1]. -/

noncomputable section

open Real Set Filter
open scoped ContDiff Topology

namespace UV.ExpandedRadialOperator

theorem transition_deriv_zero {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) :
    deriv smoothTransition x = 0 := by
  have hd : HasDerivAt smoothTransition (deriv smoothTransition x) x :=
    ((smoothTransition.contDiff (n := 2)).differentiable (by simp)).differentiableAt.hasDerivAt
  rcases hx with hx | hx
  · have hm : IsLocalMin smoothTransition x := Filter.Eventually.of_forall
      (fun y => by rw [smoothTransition.zero_of_nonpos hx]; exact smoothTransition.nonneg y)
    exact hm.hasDerivAt_eq_zero hd
  · have hm : IsLocalMax smoothTransition x := Filter.Eventually.of_forall
      (fun y => by rw [smoothTransition.one_of_one_le hx]; exact smoothTransition.le_one y)
    exact hm.hasDerivAt_eq_zero hd

theorem transition_deriv_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv smoothTransition x| ≤ C := by
  have hs : HasCompactSupport (deriv smoothTransition) :=
    HasCompactSupport.intro isCompact_Icc (fun x hx => by
      apply transition_deriv_zero
      by_cases h : x ≤ 0
      · exact Or.inl h
      · exact Or.inr (le_of_not_gt (fun h1 => hx ⟨(lt_of_not_ge h).le, h1.le⟩)))
  have hd := (smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := hd.bounded_above_of_compact_support hs
  exact ⟨C, (norm_nonneg _).trans (hC 0), fun x => by simpa only [Real.norm_eq_abs] using hC x⟩

def radialCutoff (t r : ℝ) :=
  smoothTransition (t*r-1) * smoothTransition (t*(1-r)-1)

theorem radialCutoff_smooth (t : ℝ) : ContDiff ℝ ∞ (radialCutoff t) := by
  exact (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const))

theorem radialCutoff_nonneg (t r : ℝ) : 0 ≤ radialCutoff t r :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

theorem radialCutoff_le_one (t r : ℝ) : radialCutoff t r ≤ 1 :=
  mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)

theorem radialCutoff_hasDerivAt (t r : ℝ) :
    HasDerivAt (radialCutoff t)
      (t * deriv smoothTransition (t*r-1) * smoothTransition (t*(1-r)-1) -
        t * smoothTransition (t*r-1) * deriv smoothTransition (t*(1-r)-1)) r := by
  have hd (x : ℝ) : HasDerivAt smoothTransition (deriv smoothTransition x) x :=
    ((smoothTransition.contDiff (n := 2)).differentiable (by simp)).differentiableAt.hasDerivAt
  have hL := (hd (t*r-1)).comp r (((hasDerivAt_id r).const_mul t).sub_const 1)
  have hR := (hd (t*(1-r)-1)).comp r
    ((((hasDerivAt_const r 1).sub (hasDerivAt_id r)).const_mul t).sub_const 1)
  convert hL.mul hR using 1
  simp only [Function.comp_apply, id_eq, Pi.sub_apply]
  ring

theorem radialCutoff_tsupport {t : ℝ} (ht : 0 < t) :
    tsupport (radialCutoff t) ⊆ Ioo 0 1 := by
  have hS : tsupport (radialCutoff t) ⊆ Icc t⁻¹ (1-t⁻¹) := by
    apply closure_minimal _ isClosed_Icc
    intro r hr
    have hL : 0 < t*r-1 := by
      by_contra! h
      exact hr (by simp [radialCutoff, smoothTransition.zero_of_nonpos h])
    have hR : 0 < t*(1-r)-1 := by
      by_contra! h
      exact hr (by simp [radialCutoff, smoothTransition.zero_of_nonpos h])
    have hleft : t⁻¹ ≤ r := by rw [← one_div, div_le_iff₀ ht]; nlinarith
    have hright : t⁻¹ ≤ 1-r := by rw [← one_div, div_le_iff₀ ht]; linarith
    exact ⟨hleft, by linarith⟩
  intro r hr
  have h := hS hr
  exact ⟨(inv_pos.mpr ht).trans_le h.1, h.2.trans_lt (by linarith [inv_pos.mpr ht])⟩

theorem radialCutoff_eventually_one {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ∀ᶠ t : ℝ in atTop, radialCutoff t r = 1 := by
  filter_upwards [eventually_ge_atTop (2/r), eventually_ge_atTop (2/(1-r))] with t hL hR
  have hleft : 1 ≤ t*r-1 := by
    have h := (div_le_iff₀ hr.1).mp hL
    linarith
  have hright : 1 ≤ t*(1-r)-1 := by
    have h := (div_le_iff₀ (show 0 < 1-r by linarith [hr.2])).mp hR
    linarith
  simp [radialCutoff, smoothTransition.one_of_one_le hleft, smoothTransition.one_of_one_le hright]

theorem radialCutoff_deriv_eventually_zero {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ∀ᶠ t : ℝ in atTop, deriv (radialCutoff t) r = 0 := by
  filter_upwards [eventually_ge_atTop (2/r), eventually_ge_atTop (2/(1-r))] with t hL hR
  have hleft : 1 ≤ t*r-1 := by
    have h := (div_le_iff₀ hr.1).mp hL
    linarith
  have hright : 1 ≤ t*(1-r)-1 := by
    have h := (div_le_iff₀ (show 0 < 1-r by linarith [hr.2])).mp hR
    linarith
  rw [(radialCutoff_hasDerivAt t r).deriv, transition_deriv_zero (Or.inr hleft),
    transition_deriv_zero (Or.inr hright)]
  ring

theorem transition_scaled_deriv_mul_bound {t r z M C : ℝ}
    (ht : 0 ≤ t) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hD : ∀ x, |deriv smoothTransition x| ≤ C) (hz : |z| ≤ M*r) :
    |t * deriv smoothTransition (t*r-1) * z| ≤ 2*M*C := by
  by_cases hd : deriv smoothTransition (t*r-1) = 0
  · simp only [hd, mul_zero, zero_mul, abs_zero]
    positivity
  have htr : t*r < 2 := by
    by_contra! h
    exact hd (transition_deriv_zero (Or.inr (by linarith)))
  calc
    _ = t * |deriv smoothTransition (t*r-1)| * |z| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht]
    _ ≤ t*C*(M*r) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hD _) ht) hz (abs_nonneg _) (mul_nonneg ht hC)
    _ = (M*C)*(t*r) := by ring
    _ ≤ (M*C)*2 := mul_le_mul_of_nonneg_left htr.le (mul_nonneg hM hC)
    _ = _ := by ring

/-- Endpoint linear vanishing cancels the growing cutoff derivative.
The resulting bound is independent of the cutoff scale. -/
theorem radialCutoff_deriv_mul_bound {t r z M C : ℝ}
    (ht : 0 ≤ t) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hD : ∀ x, |deriv smoothTransition x| ≤ C)
    (hleft : |z| ≤ M*r) (hright : |z| ≤ M*(1-r)) :
    |deriv (radialCutoff t) r * z| ≤ 4*M*C := by
  have hL := transition_scaled_deriv_mul_bound ht hM hC hD hleft
  have hR := transition_scaled_deriv_mul_bound ht hM hC hD hright
  have ha (x : ℝ) : |smoothTransition x| ≤ 1 := by
    rw [abs_of_nonneg (smoothTransition.nonneg x)]
    exact smoothTransition.le_one x
  calc
    _ = |(t * deriv smoothTransition (t*r-1) * z) * smoothTransition (t*(1-r)-1) -
        (t * deriv smoothTransition (t*(1-r)-1) * z) * smoothTransition (t*r-1)| := by
      rw [(radialCutoff_hasDerivAt t r).deriv]
      congr 1
      ring
    _ ≤ |(t * deriv smoothTransition (t*r-1) * z) * smoothTransition (t*(1-r)-1)| +
        |(t * deriv smoothTransition (t*(1-r)-1) * z) * smoothTransition (t*r-1)| := abs_sub _ _
    _ ≤ 2*M*C + 2*M*C := by
      rw [abs_mul (t * deriv smoothTransition (t*r-1) * z) (smoothTransition (t*(1-r)-1)),
        abs_mul (t * deriv smoothTransition (t*(1-r)-1) * z) (smoothTransition (t*r-1))]
      exact add_le_add
        ((mul_le_of_le_one_right (abs_nonneg _) (ha _)).trans hL)
        ((mul_le_of_le_one_right (abs_nonneg _) (ha _)).trans hR)
    _ = _ := by ring

end UV.ExpandedRadialOperator
