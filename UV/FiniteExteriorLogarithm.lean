import UV.FiniteExteriorNilpotence
import UV.GradedLogarithmVariation
import UV.GradedLorentzianReality

/-! The finite Grassmann logarithm in the actual exterior algebra.
The sole body hypothesis is that its complex scalar value is nonzero.
The positive part's nilpotence, invertibility of the full element, and
termination of the existing local-body logarithm are all conclusions. -/

noncomputable section
open scoped BigOperators

namespace UV

theorem finiteExterior_normalized_eq_positivePart {n : ℕ}
    {x : FiniteExteriorAlgebra n} {c : ℂ} (hc : c ≠ 0)
    (hbody : finiteExteriorBody n x = c) :
    algebraMap ℂ (FiniteExteriorAlgebra n) c⁻¹ * x - 1 =
      algebraMap ℂ (FiniteExteriorAlgebra n) c⁻¹ *
        (x - algebraMap ℂ (FiniteExteriorAlgebra n) (finiteExteriorBody n x)) := by
  rw [mul_sub, hbody, ← map_mul, inv_mul_cancel₀ hc, map_one]

/-- The source's term of power `j+1` vanishes as soon as `j ≥ n`. -/
theorem finiteExterior_logTerm_eq_zero {n j : ℕ}
    {x : FiniteExteriorAlgebra n} {c : ℂ} (hc : c ≠ 0)
    (hbody : finiteExteriorBody n x = c) (hnj : n ≤ j) :
    localBodyLogTerm c x j = 0 := by
  rw [localBodyLogTerm,
    pow_eq_zero_of_le (Nat.add_le_add_right hnj 1) (finiteExterior_normalized_pow hc hbody),
    smul_zero]

theorem finiteExterior_log_partial_sums_stabilize {n N : ℕ}
    {x : FiniteExteriorAlgebra n} {c : ℂ} (hc : c ≠ 0)
    (hbody : finiteExteriorBody n x = c) (hnN : n ≤ N) :
    (∑ j ∈ Finset.range N, localBodyLogTerm c x j) =
      ∑ j ∈ Finset.range n, localBodyLogTerm c x j := by
  symm
  apply Finset.sum_subset (Finset.range_mono hnN)
  intro j _ hj
  exact finiteExterior_logTerm_eq_zero hc hbody (by simpa only [Finset.mem_range, not_lt] using hj)

section Topological

variable {n : ℕ} [TopologicalSpace (FiniteExteriorAlgebra n)]

theorem finiteExterior_logTerm_summable {x : FiniteExteriorAlgebra n}
    {c : ℂ} (hc : c ≠ 0) (hbody : finiteExteriorBody n x = c) :
    Summable (localBodyLogTerm c x) := by
  apply summable_of_ne_finset_zero (s := Finset.range n)
  intro j hj
  exact finiteExterior_logTerm_eq_zero hc hbody (by simpa only [Finset.mem_range, not_lt] using hj)

/-- The exact finite sum in the source, with powers one through the number
of generators.  No norm smallness or nilpotence hypothesis is needed. -/
theorem finiteExterior_localBodyLog_eq_finite_sum {x : FiniteExteriorAlgebra n}
    {c : ℂ} (hc : c ≠ 0) (hbody : finiteExteriorBody n x = c) :
    localBodyLog c x = algebraMap ℂ (FiniteExteriorAlgebra n) (Complex.log c) +
      ∑ j ∈ Finset.range n, localBodyLogTerm c x j := by
  unfold localBodyLog
  congr 1
  apply tsum_eq_sum
  intro j hj
  exact finiteExterior_logTerm_eq_zero hc hbody (by simpa only [Finset.mem_range, not_lt] using hj)

theorem finiteExterior_localBodyLog_source_formula {x : FiniteExteriorAlgebra n}
    (hbody : finiteExteriorBody n x ≠ 0) :
    localBodyLog (finiteExteriorBody n x) x =
      algebraMap ℂ (FiniteExteriorAlgebra n) (Complex.log (finiteExteriorBody n x)) +
      ∑ j ∈ Finset.range n,
        (((-1 : ℚ) ^ j) / (j + 1 : ℚ)) •
          (algebraMap ℂ (FiniteExteriorAlgebra n) (finiteExteriorBody n x)⁻¹ *
            (x - algebraMap ℂ (FiniteExteriorAlgebra n) (finiteExteriorBody n x))) ^ (j + 1) := by
  rw [finiteExterior_localBodyLog_eq_finite_sum hbody rfl]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [localBodyLogTerm, finiteExterior_normalized_eq_positivePart hbody rfl]

/-- The same finite logarithm formula holds for any chosen scalar branch
value `ell`; in particular the two source characters need not use the same
principal branch.  Their branch condition `exp ell = c` is separate from
the algebraic termination statement, which holds for every `ell`. -/
theorem finiteExterior_compatibleBranchLog_eq_finite_sum (ell : ℂ)
    {x : FiniteExteriorAlgebra n} {c : ℂ} (hc : c ≠ 0)
    (hbody : finiteExteriorBody n x = c) :
    compatibleBranchLog ell c x = algebraMap ℂ (FiniteExteriorAlgebra n) ell +
      ∑ j ∈ Finset.range n, localBodyLogTerm c x j := by
  unfold compatibleBranchLog
  congr 1
  apply tsum_eq_sum
  intro j hj
  exact finiteExterior_logTerm_eq_zero hc hbody (by simpa only [Finset.mem_range, not_lt] using hj)

theorem finiteExterior_compatibleBranchLog_source_formula (ell : ℂ)
    {x : FiniteExteriorAlgebra n} (hbody : finiteExteriorBody n x ≠ 0) :
    compatibleBranchLog ell (finiteExteriorBody n x) x =
      algebraMap ℂ (FiniteExteriorAlgebra n) ell +
      ∑ j ∈ Finset.range n,
        (((-1 : ℚ) ^ j) / (j + 1 : ℚ)) •
          (algebraMap ℂ (FiniteExteriorAlgebra n) (finiteExteriorBody n x)⁻¹ *
            (x - algebraMap ℂ (FiniteExteriorAlgebra n) (finiteExteriorBody n x))) ^ (j + 1) := by
  rw [finiteExterior_compatibleBranchLog_eq_finite_sum ell hbody rfl]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [localBodyLogTerm, finiteExterior_normalized_eq_positivePart hbody rfl]

variable [T2Space (FiniteExteriorAlgebra n)] [IsTopologicalRing (FiniteExteriorAlgebra n)]

/-- The previously proved graded logarithmic variation now applies to the
actual finite exterior algebra from nonzero scalar body alone: the full
element's unit property and its normalized nilpotence are derived. -/
theorem finiteExterior_localBodyLog_derivative
    {σ : GradingInvolution (FiniteExteriorAlgebra n)}
    (hA : SupercommutativeGrading σ) (D : GradedDerivative σ true)
    (hD : Continuous D.d)
    (hscalar : ∀ z : ℂ, D.d (algebraMap ℂ (FiniteExteriorAlgebra n) z) = 0)
    (hparity : ∀ z : ℂ, σ.parity (algebraMap ℂ (FiniteExteriorAlgebra n) z) =
      algebraMap ℂ (FiniteExteriorAlgebra n) z)
    {x : FiniteExteriorAlgebra n} (heven : σ.parity x = x)
    (hbody : finiteExteriorBody n x ≠ 0) :
    D.d (localBodyLog (finiteExteriorBody n x) x) = Ring.inverse x * D.d x := by
  apply local_body_log_derivative_nilpotent hA D hD hscalar hparity heven
    (finiteExterior_isUnit_of_body_ne_zero hbody)
  exact finiteExterior_body_zero_isNilpotent
    (finiteExterior_normalized_body_zero hbody rfl)

theorem finiteExterior_compatibleBranchLog_derivative (ell : ℂ)
    {σ : GradingInvolution (FiniteExteriorAlgebra n)}
    (hA : SupercommutativeGrading σ) (D : GradedDerivative σ true)
    (hD : Continuous D.d)
    (hscalar : ∀ z : ℂ, D.d (algebraMap ℂ (FiniteExteriorAlgebra n) z) = 0)
    (hparity : ∀ z : ℂ, σ.parity (algebraMap ℂ (FiniteExteriorAlgebra n) z) =
      algebraMap ℂ (FiniteExteriorAlgebra n) z)
    {x : FiniteExteriorAlgebra n} (heven : σ.parity x = x)
    (hbody : finiteExteriorBody n x ≠ 0) :
    D.d (compatibleBranchLog ell (finiteExteriorBody n x) x) = Ring.inverse x * D.d x := by
  have h := finiteExterior_localBodyLog_derivative hA D hD hscalar hparity heven hbody
  simpa only [compatibleBranchLog, localBodyLog, map_add, hscalar, zero_add] using h

end Topological

end UV
