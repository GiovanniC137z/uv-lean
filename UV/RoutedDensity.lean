import UV.WilsonSoftDeterminant
import UV.FurtherTemporalAnalytic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! One oriented momentum routing of the ordinary determinant.
The first derivatives move between the k and k+p slots. The contact
is supported on the original k slot. -/
noncomputable section
open Matrix Filter
open scoped Matrix Topology Matrix.Norms.L2Operator
namespace UV.TemporalHard

variable {d : ℕ}
abbrev Routed (d : ℕ) := Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ

private theorem trace₁ (X : TemporalMatrix d) :
    (fromBlocks X (0 : TemporalMatrix d) (0 : TemporalMatrix d)
      (0 : TemporalMatrix d)).trace = X.trace := by
  simp [trace, Fintype.sum_sum_type]

/-- The constant denominator selects a logarithm germ about 1. Its
mixed derivative is the local log determinant derivative, even when
the unnormalized determinant lies on the principal cut. -/
theorem routed_log (H G C Q : TemporalMatrix d) (z : ℂ)
    (hk : IsUnit (furtherTemporalPencil H z))
    (hp : IsUnit (furtherTemporalPencil G z))
    (D : ℂ → ℂ → Routed d)
    (base : D 0 0 = fromBlocks (furtherTemporalPencil H z) 0 0 (furtherTemporalPencil G z))
    (first : HasDerivAt (fun x => D x 0) (fromBlocks 0 Qᴴ 0 0) 0)
    (second : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ (D x) 0)
    (mixed : HasDerivAt (fun x => deriv (D x) 0) (fromBlocks C 0 0 0) 0)
    (reverse : deriv (D 0) 0 = fromBlocks 0 0 Q 0) :
    deriv (fun x : ℂ => deriv (fun y : ℂ =>
      Complex.log ((D x y).det / (D 0 0).det)) 0) 0 =
      furtherTemporalCoefficient H G C Q z := by
  have unit : IsUnit (D 0 0) := by
    rw [base, Matrix.isUnit_fromBlocks_zero₂₁]
    exact ⟨hk,hp⟩
  have eq := WilsonSoft.finite_mixed_relative unit first second mixed reverse
  dsimp only at eq
  rw [← Matrix.nonsing_inv_eq_ringInverse, base, Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff
    _ _ _ (iff_of_true hk hp)] at eq
  simp only [deriv.fun_neg, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add,
    add_zero, neg_zero, trace₁] at eq
  rw [base, ← neg_inj, eq, furtherTemporalCoefficient, neg_sub]
  rfl

end UV.TemporalHard
