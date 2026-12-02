import UV.PositiveMatrixPolynomialGaussian
import Mathlib.Analysis.MeanInequalitiesPow

/-! The appendix's exact c_D = max(1,2^(D-1)) affine numerator inequality. -/
noncomputable section
open Real Matrix
open scoped NNReal BigOperators Matrix Matrix.Norms.L2Operator

namespace UV

theorem real_add_rpow_sharp {x y D : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hD : 0 ≤ D) :
    (x + y) ^ D ≤ max 1 ((2 : ℝ) ^ (D - 1)) * (x ^ D + y ^ D) := by
  have hsum : 0 ≤ x ^ D + y ^ D := add_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _)
  by_cases hD1 : D ≤ 1
  · exact (Real.rpow_add_le_add_rpow hx hy hD hD1).trans
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (le_max_left 1 ((2 : ℝ) ^ (D - 1))) hsum)
  · have h := NNReal.rpow_add_le_mul_rpow_add_rpow (⟨x, hx⟩ : ℝ≥0) (⟨y, hy⟩ : ℝ≥0)
      (le_of_not_ge hD1)
    have h' : (x + y) ^ D ≤ (2 : ℝ) ^ (D - 1) * (x ^ D + y ^ D) := by exact_mod_cast h
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) hsum)

/-- The exact appendix numerator inequality, using an actual invertible
Gaussian factor rather than an assumed change-of-variable estimate. -/
theorem sharp_affine_gaussian_numerator_bound
    {J : Type*} [Fintype J] [DecidableEq J]
    (A T : Matrix J J ℝ) (hT : T.det ≠ 0) (hfactor : A = T.transpose * T)
    (x μ : EuclideanSpace ℝ J) {B D : ℝ} (hB : 0 ≤ B) (hμ : ‖μ‖ ≤ B) (hD : 0 ≤ D) :
    1 + ‖x‖ ^ D ≤ 1 + max 1 ((2 : ℝ) ^ (D - 1)) * B ^ D +
      max 1 ((2 : ℝ) ^ (D - 1)) * ‖A⁻¹‖ ^ (D / 2) *
        ‖(Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) T (x + μ)‖ ^ D := by
  let e := realMatrixEuclideanEquiv T hT
  let y := e (x + μ)
  have hop := e.symm.toContinuousLinearMap.le_opNorm y
  change ‖e.symm y‖ ≤ ‖(Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) T⁻¹‖ * ‖y‖ at hop
  have hinv : e.symm y = x + μ := e.symm_apply_apply _
  rw [hinv, ← Matrix.cstar_norm_def] at hop
  have hn : ‖x‖ ≤ ‖T⁻¹‖ * ‖y‖ + B := by
    have hs := norm_sub_le (x + μ) μ
    rw [add_sub_cancel_right] at hs
    linarith
  have hp := Real.rpow_le_rpow (norm_nonneg x) hn hD
  have ha := real_add_rpow_sharp
    (mul_nonneg (norm_nonneg T⁻¹) (norm_nonneg y)) hB hD
  rw [Real.mul_rpow (norm_nonneg T⁻¹) (norm_nonneg y),
    real_matrix_factor_inverse_rpow A T hfactor D] at ha
  change 1 + ‖x‖ ^ D ≤ 1 + max 1 ((2 : ℝ) ^ (D - 1)) * B ^ D +
    max 1 ((2 : ℝ) ^ (D - 1)) * ‖A⁻¹‖ ^ (D / 2) * ‖y‖ ^ D
  nlinarith

end UV
