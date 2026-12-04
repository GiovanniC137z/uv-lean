import UV.ContinueRoughCurvatureGreen

/-! Uniform charged Green estimates in the actual depth coordinate.
These bounds prove the exponential confinement and its positive lower
bound on bounded differences in a deep annulus. They make no assumption
about a heat kernel or its duration integral.
-/

noncomputable section
open Real MeasureTheory Set

namespace UV.ExpandedNormalWord

open UV.RoughCurvature

theorem collarModeGreen_charged_factorization (j : ℤ) (hj : j ≠ 0)
    (z w : ℝ) :
    collarModeGreen j z w =
      (exp (-|(j : ℝ)| * |z - w|) / (2 * |(j : ℝ)|)) *
        (1 - exp (-2 * |(j : ℝ)| * min z w)) := by
  have hsplit : z + w = |z - w| + 2 * min z w := by
    rcases le_total z w with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
      ring
  have he : exp (-|(j : ℝ)| * (z + w)) =
      exp (-|(j : ℝ)| * |z - w|) * exp (-2 * |(j : ℝ)| * min z w) := by
    rw [← exp_add]
    congr 1
    rw [hsplit]
    ring
  rw [collarModeGreen, if_neg hj, he]
  ring

theorem collarModeGreen_charged_exponential_upper (j : ℤ) (hj : j ≠ 0)
    (z w : ℝ) :
    collarModeGreen j z w ≤ exp (-|(j : ℝ)| * |z - w|) / (2 * |(j : ℝ)|) := by
  rw [collarModeGreen_charged_factorization j hj]
  apply mul_le_of_le_one_right (div_nonneg (exp_pos _).le (by positivity))
  linarith [exp_pos (-2 * |(j : ℝ)| * min z w)]

def chargedGreenDeepConstant (j : ℤ) (C : ℝ) : ℝ :=
  (exp (-|(j : ℝ)| * C) / (2 * |(j : ℝ)|)) *
    (1 - exp (-2 * |(j : ℝ)|))

theorem chargedGreenDeepConstant_pos (j : ℤ) (hj : j ≠ 0) (C : ℝ) :
    0 < chargedGreenDeepConstant j C := by
  have ha : 0 < |(j : ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
  exact mul_pos (div_pos (exp_pos _) (by positivity))
    (sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith)))

/-- The exact charged Green factor is uniformly positive when both
depths are at least one and their difference is bounded. -/
theorem collarModeGreen_charged_deep_lower (j : ℤ) (hj : j ≠ 0)
    {z w C : ℝ} (hz : 1 ≤ z) (hw : 1 ≤ w) (hdiff : |z - w| ≤ C) :
    chargedGreenDeepConstant j C ≤ collarModeGreen j z w := by
  have ha : 0 < |(j : ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
  have hm : 1 ≤ min z w := le_min hz hw
  have h_exp : exp (-|(j : ℝ)| * C) ≤ exp (-|(j : ℝ)| * |z - w|) := by
    apply exp_le_exp.mpr
    nlinarith
  have h_tail : 1 - exp (-2 * |(j : ℝ)|) ≤
      1 - exp (-2 * |(j : ℝ)| * min z w) := by
    have ht : exp (-2 * |(j : ℝ)| * min z w) ≤ exp (-2 * |(j : ℝ)|) := by
      apply exp_le_exp.mpr
      nlinarith
    linarith
  rw [collarModeGreen_charged_factorization j hj]
  unfold chargedGreenDeepConstant
  apply mul_le_mul
  · exact div_le_div_of_nonneg_right h_exp (by positivity)
  · exact h_tail
  · exact (sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith))).le
  · exact div_nonneg (exp_pos _).le (by positivity)

end UV.ExpandedNormalWord
