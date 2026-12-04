import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Complex.Basic

/-! The retained open line and the closed determinant at the same finite regulator. -/
noncomputable section
open Matrix

namespace UV.ChargedReduction

/-- Both conclusions use the same background blocks. Invertibility of the full
matrix follows from the two invertibilities assumed in the manuscript. -/
theorem retained_inverse_and_determinant {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (B : Matrix ι ι ℂ) (E : Matrix ι κ ℂ) (F : Matrix κ ι ℂ) (H : Matrix κ κ ℂ)
    (hH : IsUnit H) (hS : IsUnit (B - E * H⁻¹ * F)) :
    ((fromBlocks B E F H)⁻¹).toBlocks₁₁ = (B - E * H⁻¹ * F)⁻¹ ∧
      (fromBlocks B E F H).det = H.det * (B - E * H⁻¹ * F).det := by
  letI := hH.invertible
  have hs : IsUnit (B - E * ⅟H * F) := by simpa only [invOf_eq_nonsing_inv] using hS
  letI := hs.invertible
  letI := fromBlocks₂₂Invertible B E F H
  constructor
  · rw [← invOf_eq_nonsing_inv, invOf_fromBlocks₂₂_eq, toBlocks_fromBlocks₁₁]
    simp only [invOf_eq_nonsing_inv]
  · simpa only [invOf_eq_nonsing_inv] using det_fromBlocks₂₂ B E F H

end UV.ChargedReduction
