import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.StarOrdered
import Mathlib.Tactic

/-! Actual weighted least squares and nonnegative residual for the Gaussian
completion in `eq:complete-square`. All widths are positive and the rectangular
routing has injective column action. -/
noncomputable section
open scoped BigOperators Matrix
open Matrix

namespace UV

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def weightedRoutingGram (C : Matrix I J ℝ) (w : I → ℝ) : Matrix J J ℝ :=
  C.transpose * Matrix.diagonal w * C

def weightedRoutingShift (C : Matrix I J ℝ) (w R : I → ℝ) : J → ℝ :=
  (weightedRoutingGram C w)⁻¹ *ᵥ (C.transpose * Matrix.diagonal w) *ᵥ R

def weightedRoutingResidual (C : Matrix I J ℝ) (w R : I → ℝ) : ℝ :=
  ∑ i, w i * (R i - (C *ᵥ weightedRoutingShift C w R) i) ^ 2

omit [DecidableEq J] in
theorem weightedRoutingGram_posDef (C : Matrix I J ℝ) (w : I → ℝ)
    (hw : ∀ i, 0 < w i) (hC : Function.Injective C.mulVec) :
    (weightedRoutingGram C w).PosDef := by
  simpa only [weightedRoutingGram, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posDef_diagonal_iff.mpr hw).conjTranspose_mul_mul_same hC

theorem weightedRoutingGram_det_pos (C : Matrix I J ℝ) (w : I → ℝ)
    (hw : ∀ i, 0 < w i) (hC : Function.Injective C.mulVec) :
    0 < (weightedRoutingGram C w).det :=
  (weightedRoutingGram_posDef C w hw hC).det_pos

theorem weightedRoutingShift_normal_equation (C : Matrix I J ℝ) (w R : I → ℝ)
    (hw : ∀ i, 0 < w i) (hC : Function.Injective C.mulVec) :
    weightedRoutingGram C w *ᵥ weightedRoutingShift C w R =
      (C.transpose * Matrix.diagonal w) *ᵥ R := by
  unfold weightedRoutingShift
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (weightedRoutingGram_det_pos C w hw hC).ne'), Matrix.one_mulVec]

theorem weightedRoutingShift_orthogonal_residual (C : Matrix I J ℝ) (w R : I → ℝ)
    (hw : ∀ i, 0 < w i) (hC : Function.Injective C.mulVec) :
    C.transpose *ᵥ (fun i => w i * (R i - (C *ᵥ weightedRoutingShift C w R) i)) = 0 := by
  have h := weightedRoutingShift_normal_equation C w R hw hC
  have he : (fun i => w i * (R i - (C *ᵥ weightedRoutingShift C w R) i)) =
      Matrix.diagonal w *ᵥ (R - C *ᵥ weightedRoutingShift C w R) := by
    ext i
    simp [Matrix.mulVec_diagonal, Pi.sub_apply]
  rw [he, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← weightedRoutingGram, h, sub_self]

theorem weightedRoutingResidual_nonneg (C : Matrix I J ℝ) (w R : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ weightedRoutingResidual C w R := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

omit [DecidableEq J] in
theorem weightedRoutingGram_quadratic (C : Matrix I J ℝ) (w : I → ℝ) (x : J → ℝ) :
    x ⬝ᵥ (weightedRoutingGram C w *ᵥ x) = ∑ i, w i * (C *ᵥ x) i ^ 2 := by
  unfold weightedRoutingGram
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
    Matrix.vecMul_transpose, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mulVec_diagonal]
  ring

/-- The exact one-component completion, with the Schur residual defined as a
sum of positive weighted residual squares rather than postulated nonnegative. -/
theorem weightedRouting_complete_square (C : Matrix I J ℝ) (w R : I → ℝ)
    (hw : ∀ i, 0 < w i) (hC : Function.Injective C.mulVec) (k : J → ℝ) :
    (∑ i, w i * ((C *ᵥ k) i + R i) ^ 2) =
      (k + weightedRoutingShift C w R) ⬝ᵥ
        (weightedRoutingGram C w *ᵥ (k + weightedRoutingShift C w R)) +
      weightedRoutingResidual C w R := by
  have hort := weightedRoutingShift_orthogonal_residual C w R hw hC
  have hcross : (∑ i, (C *ᵥ (k + weightedRoutingShift C w R)) i *
      (w i * (R i - (C *ᵥ weightedRoutingShift C w R) i))) = 0 := by
    change (C *ᵥ (k + weightedRoutingShift C w R)) ⬝ᵥ
      (fun i => w i * (R i - (C *ᵥ weightedRoutingShift C w R) i)) = 0
    rw [← Matrix.vecMul_transpose C (k + weightedRoutingShift C w R),
      ← Matrix.dotProduct_mulVec, hort, dotProduct_zero]
  rw [weightedRoutingGram_quadratic]
  unfold weightedRoutingResidual
  have he : (∑ i, w i * ((C *ᵥ k) i + R i) ^ 2) =
      (∑ i, w i * (C *ᵥ (k + weightedRoutingShift C w R)) i ^ 2) +
      (∑ i, w i * (R i - (C *ᵥ weightedRoutingShift C w R) i) ^ 2) +
      2 * (∑ i, (C *ᵥ (k + weightedRoutingShift C w R)) i *
        (w i * (R i - (C *ᵥ weightedRoutingShift C w R) i))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.mulVec_add, Pi.add_apply]
    ring
  rw [he, hcross, mul_zero, add_zero]

/-- The full Euclidean-component identity, valid in particular for four
components, with the literal nonnegative residual summed over components. -/
theorem weightedRouting_complete_square_components {d : Type*} [Fintype d]
    (C : Matrix I J ℝ) (w : I → ℝ) (R : d → I → ℝ)
    (hw : ∀ i, 0 < w i) (hC : Function.Injective C.mulVec) (k : d → J → ℝ) :
    (∑ c, ∑ i, w i * ((C *ᵥ k c) i + R c i) ^ 2) =
      (∑ c, (k c + weightedRoutingShift C w (R c)) ⬝ᵥ
        (weightedRoutingGram C w *ᵥ (k c + weightedRoutingShift C w (R c)))) +
      ∑ c, weightedRoutingResidual C w (R c) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => weightedRouting_complete_square C w (R c) hw hC (k c)

theorem weightedRouting_components_residual_nonneg {d : Type*} [Fintype d]
    (C : Matrix I J ℝ) (w : I → ℝ) (R : d → I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ ∑ c, weightedRoutingResidual C w (R c) :=
  Finset.sum_nonneg fun c _ => weightedRoutingResidual_nonneg C w (R c) hw

/-- Cramer's first equality in `eq:Cramer-shift` is an actual inverse-matrix
calculation, with nonzero determinant derived from full column rank. -/
theorem weightedRoutingShift_cramer (C : Matrix I J ℝ) (w R : I → ℝ)
    (hw : ∀ i, 0 < w i) (hC : Function.Injective C.mulVec) (j : J) :
    weightedRoutingShift C w R j =
      (C.transpose * Matrix.diagonal w * C.updateCol j R).det /
        (weightedRoutingGram C w).det := by
  have hdet := (weightedRoutingGram_det_pos C w hw hC).ne'
  have h := congrFun ((weightedRoutingGram C w).det_smul_inv_mulVec_eq_cramer
    ((C.transpose * Matrix.diagonal w) *ᵥ R) (isUnit_iff_ne_zero.mpr hdet)) j
  rw [Matrix.cramer_apply] at h
  change ((weightedRoutingGram C w).det • (weightedRoutingGram C w)⁻¹ *ᵥ
    ((C.transpose * Matrix.diagonal w) *ᵥ R)) j =
      (((C.transpose * Matrix.diagonal w) * C).updateCol j
        ((C.transpose * Matrix.diagonal w) *ᵥ R)).det at h
  rw [← Matrix.mul_updateCol, Pi.smul_apply, smul_eq_mul] at h
  change (weightedRoutingGram C w).det * weightedRoutingShift C w R j = _ at h
  exact (eq_div_iff hdet).mpr (by simpa only [mul_comm] using h)

end UV
