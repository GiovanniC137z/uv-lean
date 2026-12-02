import UV.FormalBRSTLog
import UV.LegendreBRST
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Nonzero insertions under the actual completed graded exponential.
The chain rule is proved from powers and convergence.  It is then used for
the regulator variation, including the sign of the source Ward breaking.
-/

noncomputable section
open scoped BigOperators

namespace UV

variable {A : Type*} [Ring A] [Algebra ℚ A]
  {σ : GradingInvolution A}

theorem gradedDerivative_even_power_succ
    (hA : SupercommutativeGrading σ) {odd : Bool}
    (D : GradedDerivative σ odd) {X : A} (hX : σ.parity X = X) (n : ℕ) :
    D.d (X ^ (n + 1)) = (n + 1 : ℚ) • (D.d X * X ^ n) := by
  have hc : Commute X (D.d X) :=
    hA.commute false X (by simpa [koszulSign] using hX) (D.d X)
  induction n with
  | zero => simp
  | succ n ih =>
    have he : (if odd then σ.parity (X ^ (n + 1)) else X ^ (n + 1)) = X ^ (n + 1) := by
      cases odd <;> simp [hX]
    rw [pow_succ, D.leibniz, ih, he, (hc.pow_left (n + 1)).eq, smul_mul_assoc]
    rw [mul_assoc, ← pow_succ]
    simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]

theorem gradedDerivative_exp_coefficient_succ
    (hA : SupercommutativeGrading σ) {odd : Bool}
    (D : GradedDerivative σ odd) {X : A} (hX : σ.parity X = X) (n : ℕ) :
    D.d (formalExpCoefficient X (n + 1)) = D.d X * formalExpCoefficient X n := by
  rw [formalExpCoefficient, map_smul, gradedDerivative_even_power_succ hA D hX,
    smul_smul, formalExpCoefficient, mul_smul_comm]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (n + 1 : ℚ) ≠ 0 := by positivity
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

theorem completed_graded_exponential_derivative
    [TopologicalSpace A] [T2Space A] [IsTopologicalRing A]
    (hA : SupercommutativeGrading σ) {odd : Bool}
    (D : GradedDerivative σ odd) (hD : Continuous D.d)
    {X : A} (hX : σ.parity X = X)
    (hexp : Summable (formalExpCoefficient X)) :
    D.d (completedBRSTExp X) = D.d X * completedBRSTExp X := by
  have hsum := hexp.map_tsum D.d.toAddMonoidHom hD
  change D.d (∑' n, formalExpCoefficient X n) = ∑' n, D.d (formalExpCoefficient X n) at hsum
  have hder : Summable (fun n => D.d (formalExpCoefficient X n)) :=
    hexp.map D.d.toAddMonoidHom hD
  rw [completedBRSTExp, hsum, hder.tsum_eq_zero_add]
  have hzero : D.d (formalExpCoefficient X 0) = 0 := by
    simp [formalExpCoefficient, gradedDerivative_one]
  rw [hzero, zero_add]
  simp_rw [gradedDerivative_exp_coefficient_succ hA D hX]
  exact (hexp.map_tsum (LinearMap.mulLeft ℚ (D.d X)).toAddMonoidHom
    (continuous_const.mul continuous_id)).symm

/-- Antifield-independent regulator breaking of the actual partition.
The exponent relation is the algebraic source/action relation; the
insertion expectation and its minus sign are derived after summation. -/
theorem regulated_partition_insertion
    [TopologicalSpace A] [T2Space A] [IsTopologicalRing A]
    {B : Type*} [Ring B] [Algebra ℚ B] {σB : GradingInvolution B}
    (hA : SupercommutativeGrading σ)
    (s Q : GradedDerivative σ true) (Db : GradedDerivative σB true)
    (E : A →ₗ[ℚ] B) (X R : A)
    (hX : σ.parity X = X)
    (hsource : Q.d X = -s.d X - s.d R)
    (hinvariant : ∀ f, E (s.d f) = 0)
    (hdiff : ∀ f, Db.d (E f) = E (Q.d f))
    (hQ : Continuous Q.d) (hs : Continuous s.d)
    (hexp : Summable (formalExpCoefficient X)) :
    Db.d (completedBRSTPartition E X) = -E (s.d R * completedBRSTExp X) := by
  have hsExp := completed_graded_exponential_derivative hA s hs hX hexp
  have hz : E (s.d X * completedBRSTExp X) = 0 := by
    rw [← hsExp, hinvariant]
  rw [completedBRSTPartition, hdiff,
    completed_graded_exponential_derivative hA Q hQ hX hexp,
    hsource, sub_mul, neg_mul, map_sub, map_neg, hz, neg_zero, zero_sub]

end UV
