import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Util.CollectAxioms

/-! Exact ordered-index multiplicities in finite determinant coefficients.

An unordered principal minor has precisely n! orderings. Extending the
ordered sum to all index tuples is legitimate because a repeated index
gives equal matrix rows and hence a zero determinant. This establishes
the multiplicity before expanding the determinant into signed graphs.
-/

noncomputable section
open Matrix

namespace UV.DeterminantOrderings

variable {α : Type*} [Fintype α] [DecidableEq α]

private def orderingEmbedding {n : ℕ} {t : Finset α}
    (e : Fin n ≃ t) : Fin n ↪ α where
  toFun i := (e i).val
  inj' _ _ h := e.injective (Subtype.ext h)

omit [Fintype α] [DecidableEq α] in
private theorem orderingEmbedding_range {n : ℕ} {t : Finset α}
    (e : Fin n ≃ t) : Finset.univ.map (orderingEmbedding e) = t := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx
    exact hi ▸ (e i).property
  · intro hx
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩

/-- The fiber over a finite image consists exactly of the orderings
of that image, with no quotient or lost permutation multiplicity. -/
def orderingFiberEquiv (n : ℕ) (t : Finset α) :
    {f : Fin n ↪ α // Finset.univ.map f = t} ≃ (Fin n ≃ t) where
  toFun f := Equiv.ofBijective
    (fun i => (⟨f.val i, by
      exact Eq.mp (congrArg (fun s : Finset α => f.val i ∈ s) f.property)
        (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩ : t))
    ⟨fun _ _ h => f.val.injective (congrArg Subtype.val h), by
      intro j
      have hj : j.val ∈ Finset.univ.map f.val := by
        rw [f.property]
        exact j.property
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hj
      exact ⟨i, Subtype.ext hi⟩⟩
  invFun e := ⟨orderingEmbedding e, orderingEmbedding_range e⟩
  left_inv f := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    rfl
  right_inv e := by
    apply Equiv.ext
    intro i
    rfl

omit [Fintype α] [DecidableEq α] in
/-- A noninjective ordered index tuple contributes zero before any
exchange of infinite sums or any absolute-value estimate. -/
theorem repeated_index_determinant_zero (A : Matrix α α ℂ) {n : ℕ}
    (q : Fin n → α) (hq : ¬ Function.Injective q) :
    Matrix.det (fun i j => A (q i) (q j)) = 0 := by
  obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.mp hq
  apply Matrix.det_zero_of_row_eq hne
  funext k
  rw [he]

omit [DecidableEq α] in
theorem determinant_sum_all_tuples_eq_embeddings (A : Matrix α α ℂ) (n : ℕ) :
    (∑ q : Fin n → α, Matrix.det (fun i j => A (q i) (q j))) =
      ∑ q : Fin n ↪ α, Matrix.det (fun i j => A (q i) (q j)) := by
  classical
  symm
  apply Fintype.sum_of_injective
    (fun q : Fin n ↪ α => (q : Fin n → α))
    (fun _ _ h => Function.Embedding.ext (congrFun h))
    (fun q => Matrix.det (fun i j => A (q i) (q j)))
    (fun q => Matrix.det (fun i j => A (q i) (q j)))
  · intro q hq
    apply repeated_index_determinant_zero A q
    intro hi
    exact hq ⟨⟨q, hi⟩, rfl⟩
  · intro q
    rfl

/-- Counting the orderings of each image proves the exact factorial
factor in the principal-minor expansion. -/
theorem determinant_sum_embeddings (A : Matrix α α ℂ) (n : ℕ) :
    (∑ q : Fin n ↪ α, Matrix.det (fun i j => A (q i) (q j))) =
      (n.factorial : ℂ) *
        ∑ t : Finset α, if t.card = n then
          Matrix.det (fun i j : t => A i j) else 0 := by
  classical
  rw [← Fintype.sum_fiberwise (fun q : Fin n ↪ α => Finset.univ.map q),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have he := Fintype.sum_equiv (orderingFiberEquiv n t)
    (fun q => Matrix.det (fun i j => A (q.val i) (q.val j)))
    (fun _ : Fin n ≃ t => Matrix.det (fun i j : t => A i j))
    (fun q => Matrix.det_submatrix_equiv_self (orderingFiberEquiv n t q)
      (fun i j : t => A i j))
  rw [he]
  by_cases ht : t.card = n
  · rw [if_pos ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc := Fintype.card_equiv (t.equivFinOfCardEq ht).symm
    simpa only [Fintype.card_fin] using
      congrArg (fun k : ℕ => (k : ℂ) * Matrix.det (fun i j : t => A i j)) hc
  · letI : IsEmpty (Fin n ≃ t) := ⟨fun e => ht (by
        have hc := Fintype.card_congr e
        simpa only [Fintype.card_fin, Fintype.card_coe] using hc.symm)⟩
    simp only [if_neg ht, mul_zero, Finset.univ_eq_empty, Finset.sum_empty]

/-- Exact unrestricted ordered-tuple form of the degree-n principal
minor coefficient. The factor 1/n! is proved, not stipulated. -/
theorem principal_minor_sum_eq_ordered_tuples (A : Matrix α α ℂ) (n : ℕ) :
    (∑ t : Finset α, if t.card = n then
      Matrix.det (fun i j : t => A i j) else 0) =
      (n.factorial : ℂ)⁻¹ *
        ∑ q : Fin n → α, Matrix.det (fun i j => A (q i) (q j)) := by
  rw [determinant_sum_all_tuples_eq_embeddings, determinant_sum_embeddings]
  have hn : (n.factorial : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

end UV.DeterminantOrderings

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Determinant ordering audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.DeterminantOrderings.repeated_index_determinant_zero,
    `UV.DeterminantOrderings.determinant_sum_all_tuples_eq_embeddings,
    `UV.DeterminantOrderings.determinant_sum_embeddings,
    `UV.DeterminantOrderings.principal_minor_sum_eq_ordered_tuples]
  for name in roots do
    unless env.contains name do throwError "Missing determinant ordering root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved determinant ordering axiom {dependency}"
  Lean.logInfo m!"Determinant ordering roots passed: {roots.size}"
  Lean.logInfo m!"Determinant ordering namespace audit passed: {names.length}"
  Lean.logInfo m!"Determinant ordering transitive axioms: {state.axioms.toList}"
