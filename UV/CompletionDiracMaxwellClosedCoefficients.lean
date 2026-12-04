import UV.CompletionDiracMaxwellDerivatives
import UV.CompletionDiracMaxwellGraphBounds
import UV.CompletionDiracMaxwellParent
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Lean.Util.CollectAxioms

/-! The actual closed Maxwell source and its unrestricted Wick graphs.

The finite determinant polynomial has already been identified with the
expectation of the Fourier compression. Here its ordered Fourier-spin
words are split by an explicit equivalence into momentum words and spin
assignments. Absolute convergence of each physical Wick amplitude then
gives the coefficient limit. Local uniform convergence of the actual
cutoff partition identifies that same limit with its coupling derivative.

All positional pairings, repeated charged labels and permutation signs
are retained. The outer factorial is the one proved by determinant
alternation. No source-to-graph equality or coefficient convergence is a
hypothesis of the final theorem.
-/

noncomputable section
open MeasureTheory Filter Matrix Polynomial
open scoped Topology BigOperators

namespace UV.ExpandedFredholm

def maxwellClosedPairings (n : ℕ) : List (List (Fin n × Fin n)) :=
  UV.CurvatureWick.matchings (Finset.univ.toList : List (Fin n)).length
    (Finset.univ.toList : List (Fin n))

def maxwellClosedSpinSum (m L : ℝ) (n : ℕ) (q : Fin n → MaxwellMomentum) : ℂ :=
  ∑ a : Fin n → Fin 4, ∑ σ : Equiv.Perm (Fin n), ∑ μ : Fin n → Fin 4,
    ((maxwellClosedPairings n).map fun P =>
      maxwellClosedPairingAmplitude m L q a μ σ P).sum

def maxwellClosedGraphCoefficient (m L : ℝ) (n : ℕ) : ℂ :=
  (Complex.I ^ n * (n.factorial : ℂ)⁻¹) * ∑' q, maxwellClosedSpinSum m L n q

private theorem summable_list_map_sum {α β : Type*} (l : List α) (f : α → β → ℂ)
    (hf : ∀ i ∈ l, Summable (f i)) :
    Summable (fun b => (l.map fun i => f i b).sum) := by
  induction l with
  | nil => simpa only [List.map_nil, List.sum_nil] using (summable_zero : Summable (0 : β → ℂ))
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a List.mem_cons_self).add
      (ih (fun i hi => hf i (List.mem_cons_of_mem a hi)))

private theorem tsum_list_map_sum {α β : Type*} (l : List α) (f : α → β → ℂ)
    (hf : ∀ i ∈ l, Summable (f i)) :
    (∑' b, (l.map fun i => f i b).sum) = (l.map fun i => ∑' b, f i b).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, tsum_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [(hf a List.mem_cons_self).tsum_add
      (summable_list_map_sum l f (fun i hi => hf i (List.mem_cons_of_mem a hi)))]
    rw [ih (fun i hi => hf i (List.mem_cons_of_mem a hi))]

/-- The same tuple is used for the complete finite spin, polarization,
permutation and positional-pairing sum. Each constituent is absolutely
summable before any cancellation between graphs is used. -/
theorem maxwell_closed_spin_sum_summable {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (n : ℕ) :
    Summable (maxwellClosedSpinSum m L n) := by
  classical
  apply summable_sum
  intro a _
  apply summable_sum
  intro σ _
  apply summable_sum
  intro μ _
  exact summable_list_map_sum (maxwellClosedPairings n) _
    (fun P _ => maxwell_closed_graph_tuple_summable hm hL σ a μ P)

theorem maxwell_closed_spin_sum_norm_summable {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (n : ℕ) :
    Summable (fun q => ‖maxwellClosedSpinSum m L n q‖) :=
  (maxwell_closed_spin_sum_summable hm hL n).norm

/-- The infinite tuple sum can be exchanged with every finite graph
choice. The right side is the sum of the individually absolutely
convergent physical graphs, including all list multiplicities. -/
theorem maxwell_closed_graph_coefficient_expansion {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (n : ℕ) :
    maxwellClosedGraphCoefficient m L n =
      (Complex.I ^ n * (n.factorial : ℂ)⁻¹) *
        ∑ a : Fin n → Fin 4, ∑ σ : Equiv.Perm (Fin n), ∑ μ : Fin n → Fin 4,
          ((maxwellClosedPairings n).map fun P =>
            ∑' q, maxwellClosedPairingAmplitude m L q a μ σ P).sum := by
  classical
  unfold maxwellClosedGraphCoefficient maxwellClosedSpinSum
  congr 1
  rw [Summable.tsum_finsetSum (fun a _ => summable_sum (fun σ _ =>
    summable_sum (fun μ _ => summable_list_map_sum (maxwellClosedPairings n) _
      (fun P _ => maxwell_closed_graph_tuple_summable hm hL σ a μ P))))]
  apply Finset.sum_congr rfl
  intro a _
  rw [Summable.tsum_finsetSum (fun σ _ => summable_sum (fun μ _ =>
    summable_list_map_sum (maxwellClosedPairings n) _
      (fun P _ => maxwell_closed_graph_tuple_summable hm hL σ a μ P)))]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Summable.tsum_finsetSum (fun μ _ =>
    summable_list_map_sum (maxwellClosedPairings n) _
      (fun P _ => maxwell_closed_graph_tuple_summable hm hL σ a μ P))]
  apply Finset.sum_congr rfl
  intro μ _
  exact tsum_list_map_sum (maxwellClosedPairings n) _
    (fun P _ => maxwell_closed_graph_tuple_summable hm hL σ a μ P)

/-- Full four-spin carrier words and a cutoff momentum word with an
independent spin assignment are exactly equivalent, also at order zero. -/
def maxwellFullSpinWordEquiv (n : ℕ) (s : Finset MaxwellMomentum) :
    (Fin n → ↥(maxwellFullSpinCutoff s)) ≃
      ↥(maxwellMatterTupleCutoff n s) × (Fin n → Fin 4) where
  toFun q :=
    (⟨fun i => (q i).val.1,
      Fintype.mem_piFinset.mpr fun i => (Finset.mem_product.mp (q i).property).1⟩,
      fun i => (q i).val.2)
  invFun q := fun i =>
    ⟨(q.1.val i, q.2 i), Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mp q.1.property i, Finset.mem_univ _⟩⟩
  left_inv q := by
    funext i
    apply Subtype.ext
    rfl
  right_inv q := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl

theorem maxwell_full_spin_word_sum (n : ℕ) (s : Finset MaxwellMomentum)
    (F : (Fin n → MaxwellMomentum) → (Fin n → Fin 4) → ℂ) :
    (∑ q : Fin n → ↥(maxwellFullSpinCutoff s),
      F (fun i => (q i).val.1) (fun i => (q i).val.2)) =
      ∑ q ∈ maxwellMatterTupleCutoff n s, ∑ a : Fin n → Fin 4, F q a := by
  classical
  calc
    _ = ∑ qa : ↥(maxwellMatterTupleCutoff n s) × (Fin n → Fin 4), F qa.1.val qa.2 :=
      Fintype.sum_equiv (maxwellFullSpinWordEquiv n s) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_coe_sort (maxwellMatterTupleCutoff n s) (fun q => ∑ a : Fin n → Fin 4, F q a)

/-- Each actual finite parent coefficient is the componentwise momentum
cutoff of the same unrestricted physical Wick series. -/
theorem maxwell_full_spin_finite_graph_coefficient (m L : ℝ)
    (s : Finset MaxwellMomentum) (n : ℕ) :
    (maxwellDiracFiniteGraphPolynomial m L (maxwellFullSpinCutoff s)).coeff n =
      (Complex.I ^ n * (n.factorial : ℂ)⁻¹) *
        ∑ q ∈ maxwellMatterTupleCutoff n s, maxwellClosedSpinSum m L n q := by
  classical
  rw [maxwell_dirac_finite_coefficient_ordered_pairings]
  congr 1
  exact maxwell_full_spin_word_sum n s (fun q a =>
    ∑ σ : Equiv.Perm (Fin n), ∑ μ : Fin n → Fin 4,
      ((maxwellClosedPairings n).map fun P =>
        maxwellClosedPairingAmplitude m L q a μ σ P).sum)

private theorem finite_sum_list_map_sum {α β : Type*} (s : Finset β)
    (l : List α) (f : α → β → ℂ) :
    (∑ b ∈ s, (l.map fun i => f i b).sum) =
      (l.map fun i => ∑ b ∈ s, f i b).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, Finset.sum_const_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem maxwell_full_spin_finite_graph_coefficient_expanded (m L : ℝ)
    (s : Finset MaxwellMomentum) (n : ℕ) :
    (maxwellDiracFiniteGraphPolynomial m L (maxwellFullSpinCutoff s)).coeff n =
      (Complex.I ^ n * (n.factorial : ℂ)⁻¹) *
        ∑ a : Fin n → Fin 4, ∑ σ : Equiv.Perm (Fin n), ∑ μ : Fin n → Fin 4,
          ((maxwellClosedPairings n).map fun P =>
            ∑ q ∈ maxwellMatterTupleCutoff n s,
              maxwellClosedPairingAmplitude m L q a μ σ P).sum := by
  classical
  rw [maxwell_full_spin_finite_graph_coefficient]
  congr 1
  unfold maxwellClosedSpinSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro μ _
  exact finite_sum_list_map_sum _ _ _

theorem maxwell_full_spin_graph_coefficients_tendsto {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (n : ℕ) :
    Tendsto (fun s : Finset MaxwellMomentum =>
      (maxwellDiracFiniteGraphPolynomial m L (maxwellFullSpinCutoff s)).coeff n)
      atTop (𝓝 (maxwellClosedGraphCoefficient m L n)) := by
  simp only [maxwell_full_spin_finite_graph_coefficient, maxwellClosedGraphCoefficient]
  exact ((maxwell_closed_spin_sum_summable hm hL n).hasSum.comp
    (maxwell_matter_tuple_cutoff_cofinal n)).const_mul _

/-- Equality holds as functions of the complex coupling, before taking
any derivative. It is the literal Gaussian expectation identity. -/
theorem maxwell_dirac_cutoff_partition_eq_polynomial {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset (MaxwellMomentum × Fin 4)) :
    maxwellDiracCutoffPartition hm hL s =
      fun z => (maxwellDiracFiniteGraphPolynomial m L s).eval z := by
  funext z
  exact (maxwell_dirac_finite_graph_identity hm hL s z).2.trans
    (maxwell_dirac_finite_graph_polynomial_eval m L s z).symm

private theorem complex_polynomial_iterated_deriv (p : ℂ[X]) (n : ℕ) :
    iteratedDeriv n (fun z => p.eval z) =
      fun z => (Polynomial.derivative^[n] p).eval z := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, Function.iterate_zero_apply]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    rw [Polynomial.deriv, Function.iterate_succ_apply']

theorem complex_polynomial_taylor_coefficient (p : ℂ[X]) (n : ℕ) :
    iteratedDeriv n (fun z => p.eval z) 0 / (n.factorial : ℂ) = p.coeff n := by
  rw [complex_polynomial_iterated_deriv]
  change (((Polynomial.derivative^[n]) p).eval 0) / _ = _
  simp only [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp only [zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero n)

theorem maxwell_dirac_cutoff_taylor_eq_coefficient {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset (MaxwellMomentum × Fin 4)) (n : ℕ) :
    iteratedDeriv n (maxwellDiracCutoffPartition hm hL s) 0 / (n.factorial : ℂ) =
      (maxwellDiracFiniteGraphPolynomial m L s).coeff n := by
  rw [maxwell_dirac_cutoff_partition_eq_polynomial hm hL s]
  exact complex_polynomial_taylor_coefficient _ n

/-- At every fixed positive depth, each actual entire partition
coefficient is exactly the unrestricted physical closed Wick graph sum.
Convergence of derivatives comes from the common Gaussian disc bound;
convergence of graph sums comes independently from the charged-line
majorant. Uniqueness of their common finite-cutoff limit identifies them. -/
theorem maxwell_dirac_partition_taylor_eq_closed_graphs {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (n : ℕ) :
    iteratedDeriv n (maxwellTransversePartition hm hL) 0 / (n.factorial : ℂ) =
      maxwellClosedGraphCoefficient m L n := by
  have hsource : Tendsto (fun s : Finset MaxwellMomentum =>
      (maxwellDiracFiniteGraphPolynomial m L (maxwellFullSpinCutoff s)).coeff n)
      atTop (𝓝 (iteratedDeriv n (maxwellTransversePartition hm hL) 0 /
        (n.factorial : ℂ))) := by
    simpa only [maxwell_dirac_cutoff_taylor_eq_coefficient] using
      (maxwell_dirac_cutoff_taylor_coefficients_tendsto hm hL n).comp
        maxwell_full_spin_cutoff_tendsto
  exact tendsto_nhds_unique hsource (maxwell_full_spin_graph_coefficients_tendsto hm hL n)

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Closed Maxwell coefficient audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_closed_spin_sum_summable,
    `UV.ExpandedFredholm.maxwell_closed_spin_sum_norm_summable,
    `UV.ExpandedFredholm.maxwell_closed_graph_coefficient_expansion,
    `UV.ExpandedFredholm.maxwell_full_spin_word_sum,
    `UV.ExpandedFredholm.maxwell_full_spin_finite_graph_coefficient,
    `UV.ExpandedFredholm.maxwell_full_spin_finite_graph_coefficient_expanded,
    `UV.ExpandedFredholm.maxwell_full_spin_graph_coefficients_tendsto,
    `UV.ExpandedFredholm.maxwell_dirac_cutoff_partition_eq_polynomial,
    `UV.ExpandedFredholm.complex_polynomial_taylor_coefficient,
    `UV.ExpandedFredholm.maxwell_dirac_cutoff_taylor_eq_coefficient,
    `UV.ExpandedFredholm.maxwell_dirac_partition_taylor_eq_closed_graphs]
  for name in roots do
    unless env.contains name do throwError "Missing closed Maxwell coefficient root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved closed Maxwell coefficient axiom {dependency}"
  Lean.logInfo m!"Closed Maxwell coefficient roots passed: {roots.size}"
  Lean.logInfo m!"Closed Maxwell coefficient namespace audit passed: {names.length}"
  Lean.logInfo m!"Closed Maxwell coefficient transitive axioms: {state.axioms.toList}"
