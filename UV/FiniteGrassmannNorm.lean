import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! The coefficient realization of a finite Grassmann truncation.
The product retains the disjoint-set convolution and its actual inversion
sign.  Its coefficient ℓ¹ norm is submultiplicative without dropping either
the convolution or the Koszul sign from the definition. -/

noncomputable section
open scoped BigOperators

namespace UV

/-- Coefficients of ordered Grassmann monomials in `n` generators. -/
abbrev FiniteGrassmannCoefficients (n : ℕ) := Finset (Fin n) → ℂ

def grassmannShuffleSign {n : ℕ} (u v : Finset (Fin n)) : ℂ :=
  (-1) ^ ((u ×ˢ v).filter (fun p => p.2 < p.1)).card

def finiteGrassmannMul {n : ℕ}
    (a b : FiniteGrassmannCoefficients n) : FiniteGrassmannCoefficients n :=
  fun w => ∑ u, ∑ v,
    if Disjoint u v ∧ u ∪ v = w then grassmannShuffleSign u v * a u * b v else 0

def finiteGrassmannNorm {n : ℕ} (a : FiniteGrassmannCoefficients n) : ℝ :=
  ∑ u, ‖a u‖

theorem grassmannShuffleSign_norm {n : ℕ} (u v : Finset (Fin n)) :
    ‖grassmannShuffleSign u v‖ = 1 := by
  simp [grassmannShuffleSign]

theorem finiteGrassmannNorm_nonneg {n : ℕ} (a : FiniteGrassmannCoefficients n) :
    0 ≤ finiteGrassmannNorm a := Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem finiteGrassmannNorm_zero_iff {n : ℕ} (a : FiniteGrassmannCoefficients n) :
    finiteGrassmannNorm a = 0 ↔ a = 0 := by
  rw [finiteGrassmannNorm, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _)]
  simp only [Finset.mem_univ, true_implies, norm_eq_zero]
  exact ⟨fun h => funext h, fun h u => congrFun h u⟩

theorem finiteGrassmannNorm_triangle {n : ℕ}
    (a b : FiniteGrassmannCoefficients n) :
    finiteGrassmannNorm (a + b) ≤ finiteGrassmannNorm a + finiteGrassmannNorm b := by
  simp only [finiteGrassmannNorm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun u _ => norm_add_le (a u) (b u))

theorem finiteGrassmannNorm_smul {n : ℕ}
    (z : ℂ) (a : FiniteGrassmannCoefficients n) :
    finiteGrassmannNorm (z • a) = ‖z‖ * finiteGrassmannNorm a := by
  simp only [finiteGrassmannNorm, Pi.smul_apply, norm_smul, Finset.mul_sum]

theorem finiteGrassmann_coefficient_bound {n : ℕ}
    (a : FiniteGrassmannCoefficients n) (u : Finset (Fin n)) :
    ‖a u‖ ≤ finiteGrassmannNorm a :=
  Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ u)

/-- Every pair of monomials contributes to exactly its union, provided
the two supports are disjoint.  This is the finite convolution identity
that makes the coefficient norm estimate sharp. -/
theorem grassmann_convolution_norm_sum {n : ℕ}
    (a b : FiniteGrassmannCoefficients n) :
    (∑ w : Finset (Fin n), ∑ u : Finset (Fin n), ∑ v : Finset (Fin n),
      if Disjoint u v ∧ u ∪ v = w then ‖a u‖ * ‖b v‖ else 0) =
      ∑ u : Finset (Fin n), ∑ v : Finset (Fin n),
        if Disjoint u v then ‖a u‖ * ‖b v‖ else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : Disjoint u v
  · simp [h]
  · simp [h]

theorem finiteGrassmannNorm_submultiplicative {n : ℕ}
    (a b : FiniteGrassmannCoefficients n) :
    finiteGrassmannNorm (finiteGrassmannMul a b) ≤
      finiteGrassmannNorm a * finiteGrassmannNorm b := by
  calc
    finiteGrassmannNorm (finiteGrassmannMul a b) ≤
        ∑ w : Finset (Fin n), ∑ u : Finset (Fin n), ∑ v : Finset (Fin n),
          if Disjoint u v ∧ u ∪ v = w then ‖a u‖ * ‖b v‖ else 0 := by
      unfold finiteGrassmannNorm finiteGrassmannMul
      apply Finset.sum_le_sum
      intro w _
      calc
        _ ≤ ∑ u, ‖∑ v, if Disjoint u v ∧ u ∪ v = w then
            grassmannShuffleSign u v * a u * b v else 0‖ := norm_sum_le _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro u _
          calc
            _ ≤ ∑ v, ‖if Disjoint u v ∧ u ∪ v = w then
                grassmannShuffleSign u v * a u * b v else 0‖ := norm_sum_le _ _
            _ = _ := by
              apply Finset.sum_congr rfl
              intro v _
              split_ifs <;> simp [grassmannShuffleSign_norm]
    _ = ∑ u : Finset (Fin n), ∑ v : Finset (Fin n),
        if Disjoint u v then ‖a u‖ * ‖b v‖ else 0 :=
      grassmann_convolution_norm_sum a b
    _ ≤ ∑ u : Finset (Fin n), ∑ v : Finset (Fin n), ‖a u‖ * ‖b v‖ := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    _ = finiteGrassmannNorm a * finiteGrassmannNorm b := by
      simp only [finiteGrassmannNorm, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

end UV
