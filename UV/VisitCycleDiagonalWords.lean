import UV.VisitCycleWordWeight
import UV.ThermalDuhamelDiagonal
import Mathlib.Algebra.BigOperators.Fin

/-! A finite family of complex diagonal charged arrows. For the traced
words it is enough to control bounded zero-weight factors and the
appropriate positive Schatten moments of the remaining arrows. -/

noncomputable section
open Finset Real UV.ThermalPair.Duhamel
open scoped ComplexInnerProductSpace
namespace UV.VisitCycle

variable {V E J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- With diagonal amplitudes of norm at most one, the absolute trace of
a product is controlled by the sum of its positive-weight moments. -/
private theorem weighted_diagonal_summable {I : Type*} [Fintype I] (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (total : 1 ≤ ∑ i, w i) (a : I → J → ℂ)
    (bound : ∀ i j, ‖a i j‖ ≤ 1)
    (moment : ∀ i, 0 < w i → Summable (fun j => ‖a i j‖ ^ (w i)⁻¹)) :
    Summable (fun j => ‖∏ i, a i j‖) := by
  classical
  let mass := fun i j => if 0 < w i then ‖a i j‖ ^ (w i)⁻¹ else 0
  have hm (i j) : 0 ≤ mass i j := by
    dsimp [mass]
    split <;> positivity
  have sm (i) : Summable (mass i) := by
    by_cases p : 0 < w i
    · simpa [mass, p] using moment i p
    · simpa [mass, p] using (summable_zero : Summable (fun _ : J => (0 : ℝ)))
  apply (summable_sum (s := univ) (fun i _ => sm i)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro j
  let M := ∑ i, mass i j
  have hM : 0 ≤ M := sum_nonneg (fun i _ => hm i j)
  change ‖∏ i, a i j‖ ≤ M
  rw [norm_prod]
  by_cases large : 1 ≤ M
  · exact (prod_le_one (fun i _ => norm_nonneg _) (fun i _ => bound i j)).trans large
  have each (i : I) : ‖a i j‖ ≤ M ^ w i := by
    by_cases p : 0 < w i
    · have le : mass i j ≤ M := single_le_sum (fun k _ => hm k j) (mem_univ i)
      rw [show mass i j = ‖a i j‖ ^ (w i)⁻¹ by simp [mass,p]] at le
      simpa [← Real.rpow_mul (norm_nonneg _), p.ne'] using
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) le p.le
    · rw [show w i = 0 by linarith [hw i], Real.rpow_zero]
      exact bound i j
  calc
    _ ≤ ∏ i, M ^ w i := prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => each i)
    _ = M ^ (∑ i, w i) := (Real.rpow_sum_of_nonneg hM (fun i _ => hw i)).symm
    _ ≤ M := by
      rcases eq_or_lt_of_le hM with eq | positive
      · rw [← eq, Real.zero_rpow (by linarith : ∑ i, w i ≠ 0)]
      · simpa using Real.rpow_le_rpow_of_exponent_ge positive (le_of_not_ge large) total

omit [CompleteSpace H] in
private theorem word_action {K : Type*} (e : HilbertBasis J ℂ H) (A : K → Op H)
    (a : K → J → ℂ) (diag : ∀ k j, A k (e j) = a k j • e j) (ops : List K) (j : J) :
    (ops.map A).prod (e j) = (ops.map (fun k => a k j)).prod • e j := by
  induction ops with
  | nil => simp
  | cons k tail ih => simp [List.prod_cons, ContinuousLinearMap.mul_apply, ih, diag, smul_smul, mul_comm]

/-- Charged arrows compose in path order: the first arrow acts first. -/
def Word.action {src dst : E → V} {n : ℕ} (W : Word src dst n) (A : E → Op H) : Op H :=
  ((List.ofFn W.edge).reverse.map A).prod

/-- The ordered action specialized in the common-basis diagonal theorem. -/
abbrev Word.diagonalAction {src dst : E → V} {n : ℕ} (W : Word src dst n) (A : E → Op H) : Op H :=
  W.action A

/-- Nuclearity for a finite, common-basis diagonal graph with complex
entries, including zero-weight bounded arrows, repeated arrows, and
parallel arrows. At each positive weight `w` the diagonal Schatten
condition is absolute summability to power `1/w`. -/
theorem Word.diagonal_action_nuclear [Fintype V] [Fintype E] {src dst : E → V}
    (w : E → ℝ) (hw : ∀ k, 0 ≤ w k)
    (cycles : ∀ {l}, ∀ W : Word src dst l, W.SimpleCycle → 1 ≤ W.weight w)
    (e : HilbertBasis J ℂ H) (A : E → Op H) (a : E → J → ℂ)
    (chart : (∑ k, ‖A k‖) < 1) (diag : ∀ k j, A k (e j) = a k j • e j)
    (moment : ∀ k, 0 < w k → Summable (fun j => ‖a k j‖ ^ (w k)⁻¹))
    {n : ℕ} (W : Word src dst n)
    (h : Fintype.card V ≤ n ∨ (0 < n ∧ W.vertex 0 = W.vertex (Fin.last n))) :
    NuclearCost J (W.diagonalAction A) (∑' j, ‖∏ i, a (W.edge i) j‖) := by
  classical
  have bound (k : E) (j : J) : ‖a k j‖ ≤ 1 := by
    have le := (A k).le_opNorm (e j)
    rw [diag, norm_smul, e.orthonormal.norm_eq_one, mul_one, mul_one] at le
    exact le.trans ((single_le_sum (fun p _ => norm_nonneg (A p)) (mem_univ k)).trans chart.le)
  have total := W.weight_ge_one w hw cycles h
  have tr := weighted_diagonal_summable (fun i => w (W.edge i)) (fun i => hw _) total
    (fun i => a (W.edge i)) (fun i => bound _) (fun i => moment _)
  let T := W.diagonalAction A
  have eig (j : J) : T (e j) = (∏ i, a (W.edge i) j) • e j := by
    simpa [T, Word.diagonalAction, Word.action, List.map_reverse, List.map_ofFn, List.prod_ofFn] using
      word_action e A a diag (List.ofFn W.edge).reverse j
  let rank := fun j => (innerSL ℂ (e j)).smulRight (T (e j))
  have cost (j : J) : ‖e j‖ * ‖T (e j)‖ = ‖∏ i, a (W.edge i) j‖ := by
    rw [eig, norm_smul, e.orthonormal.norm_eq_one, mul_one, one_mul]
  have sm := tr.congr (fun j => (cost j).symm)
  have sr : Summable rank := sm.of_norm_bounded (fun j => by
    simp [rank, ContinuousLinearMap.norm_smulRight_apply])
  refine ⟨e, fun j => T (e j), sm, (tsum_congr cost).le, ?_⟩
  change HasSum rank T
  suffices eq : (∑' j, rank j) = T by simpa only [eq] using sr.hasSum
  ext x
  apply ((ContinuousLinearMap.apply ℂ H x).hasSum sr.hasSum).unique
  convert (e.hasSum_repr x).mapL T using 1
  funext j
  simp [rank, e.repr_apply_apply]

end UV.VisitCycle
