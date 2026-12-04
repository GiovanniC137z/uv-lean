import UV.CompletionDiracMaxwellExternalEndpoints
import UV.CompletionDiracMaxwellOpenPhotonCoefficients
import Lean.Util.CollectAxioms

/-! Literal open-source coefficients in the charged routing cutoff box.

The source's finite assignment sum is transported by the proved bijection
to terminal spins, internal spins and internal matter momenta. The global
external modes, graph incidence and deterministic endpoint constant are
fixed throughout this momentum sum. All photon contractions, including
the external photon word, remain in one positional matching list.
-/

noncomputable section
open Matrix MeasureTheory Filter
open scoped Topology

namespace UV.ExpandedFredholm

variable {r β : Type*} [Fintype r] [DecidableEq r] [Fintype β]

def maxwellExternalOpenTupleWick (m L : ℝ)
    (left right : r → MaxwellMomentum × Fin 4) (σ : Equiv.Perm r) (lengths : r → ℕ)
    (j : ℕ) (τ : Equiv.Perm (Fin j)) (terminal : maxwellOpenActivePaths lengths → Fin 4)
    (a : MaxwellOpenLineIndex j lengths → Fin 4) (K₀ : ℂ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4)
    (q : Fin (Fintype.card (MaxwellOpenLineIndex j lengths)) → MaxwellMomentum) : ℂ :=
  let N := Fintype.card (MaxwellOpenLineIndex j lengths) +
    Fintype.card (maxwellOpenActivePaths lengths)
  ∑ μ : Fin N → Fin 4,
    ((UV.CurvatureWick.matchings (Finset.univ.toList : List (Fin N ⊕ β)).length
      (Finset.univ.toList : List (Fin N ⊕ β))).map fun P =>
      maxwellMarkedGraphTupleAmplitude (maxwellExternalOpenIncidence j lengths left right σ τ)
        m L (maxwellExternalOpenConstant m left right σ lengths j τ terminal K₀)
        (maxwellExternalOpenOutSpin j lengths left σ τ a)
        (maxwellExternalOpenInSpin j lengths terminal a) μ ep em P q).sum

omit [DecidableEq r] in
/-- Each actual assigned Wick summand has precisely the global graph,
the global fixed endpoint factors, and its canonical matter tuple. -/
theorem maxwell_open_external_assigned_wick (m L : ℝ) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellMomentum × Fin 4)
    (hs : maxwellExternalEndpointSupport left right ⊆ s)
    (σ : Equiv.Perm r) (lengths : r → ℕ) (j : ℕ) (τ : Equiv.Perm (Fin j))
    (terminal : maxwellOpenActivePaths lengths → Fin 4)
    (a : MaxwellOpenLineIndex j lengths → Fin 4) (p : MaxwellOpenLineIndex j lengths → s)
    (K₀ : ℂ) (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    maxwellOpenAssignedPhotonWick m L s (maxwellExternalLeftIndex s left right hs)
      (maxwellExternalRightIndex s left right hs) σ lengths j
      ((maxwellOpenAssignmentEquiv s j lengths).symm (terminal, (a, p))).1 τ
      ((maxwellOpenAssignmentEquiv s j lengths).symm (terminal, (a, p))).2 K₀ ep em =
      maxwellExternalOpenTupleWick m L left right σ lengths j τ terminal a K₀ ep em
        ((fun i => (p i).val) ∘ (Fintype.equivFin (MaxwellOpenLineIndex j lengths)).symm) := by
  simp only [maxwellOpenAssignedPhotonWick, maxwellExternalOpenTupleWick,
    maxwell_external_assignment_incidence, maxwell_external_assignment_constant,
    maxwell_external_assignment_out_spin, maxwell_external_assignment_in_spin,
    maxwell_open_assignment_matter, maxwellMarkedGraphTupleAmplitude]

omit [DecidableEq r] in
def maxwellExternalOpenOrderCutoff (m L : ℝ) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellMomentum × Fin 4) (σ : Equiv.Perm r) (lengths : r → ℕ)
    (j : ℕ) (τ : Equiv.Perm (Fin j)) (K₀ : ℂ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) : ℂ := by
  classical
  exact ∑ terminal : maxwellOpenActivePaths lengths → Fin 4,
    ∑ a : MaxwellOpenLineIndex j lengths → Fin 4,
      ∑ q ∈ maxwellMatterTupleCutoff (Fintype.card (MaxwellOpenLineIndex j lengths)) s,
        maxwellExternalOpenTupleWick m L left right σ lengths j τ terminal a K₀ ep em q

open scoped Classical in
/-- The physical assignment sum is exactly the componentwise matter
cutoff used by the unrestricted routing limit. There is no multiplicity
or routing-injectivity hypothesis in this finite identity. -/
theorem maxwell_open_external_assignment_sum (m L : ℝ) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellMomentum × Fin 4)
    (hs : maxwellExternalEndpointSupport left right ⊆ s)
    (σ : Equiv.Perm r) (lengths : r → ℕ) (j : ℕ) (τ : Equiv.Perm (Fin j))
    (K₀ : ℂ) (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    (∑ q : Fin j → MaxwellParentIndex s,
      ∑ u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i,
        maxwellOpenAssignedPhotonWick m L s (maxwellExternalLeftIndex s left right hs)
          (maxwellExternalRightIndex s left right hs) σ lengths j q τ u K₀ ep em) =
      maxwellExternalOpenOrderCutoff m L s left right σ lengths j τ K₀ ep em := by
  rw [maxwell_open_assignment_sum]
  unfold maxwellExternalOpenOrderCutoff
  apply Finset.sum_congr rfl
  intro terminal _
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [maxwell_open_external_assigned_wick]
  rw [← maxwell_canonical_momentum_tuple_sum (MaxwellOpenLineIndex j lengths) s
    (maxwellExternalOpenTupleWick m L left right σ lengths j τ terminal a K₀ ep em)]
  have same_univ (u v : Fintype (MaxwellOpenLineIndex j lengths → s)) :
      @Finset.univ _ u = @Finset.univ _ v :=
    congrArg (@Finset.univ (MaxwellOpenLineIndex j lengths → s)) (Subsingleton.elim u v)
  apply Finset.sum_congr (same_univ _ _)
  intro q _
  rfl

def maxwellExternalOpenCoefficientCutoff (m L : ℝ) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) : ℂ :=
  ∑ p ∈ Finset.antidiagonal k, ∑ σ : Equiv.Perm r,
    ∑ lengths ∈ Finset.finsuppAntidiag (Finset.univ : Finset r) p.2,
      ∑ τ : Equiv.Perm (Fin p.1),
        maxwellExternalOpenOrderCutoff m L s left right σ lengths p.1 τ
          ((p.1.factorial : ℂ)⁻¹ * ((Equiv.Perm.sign σ : ℤ) : ℂ)) ep em

/-- The coefficient of the actual expected finite parent is the exact
global fixed-mode routing-box sum. The cutoff contains the external
support explicitly; its eventual inclusion is proved separately. -/
theorem maxwell_parent_open_photon_coefficient_routing {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellMomentum × Fin 4)
    (hs : maxwellExternalEndpointSupport left right ⊆ s) (k : ℕ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    (maxwellParentOpenPhotonPolynomial m L s
      (maxwellFixedModeReadout s (maxwellExternalLeftIndex s left right hs))
      (maxwellFixedModeInjection s (maxwellExternalRightIndex s left right hs)) ep em).coeff k =
      maxwellExternalOpenCoefficientCutoff m L s left right k ep em := by
  rw [maxwell_parent_fixed_open_photon_polynomial_coefficient hm hL]
  simp only [maxwellOpenCoefficientPhotonWickTerm, Fintype.sum_sigma,
    Fintype.sum_prod_type]
  unfold maxwellExternalOpenCoefficientCutoff
  conv_rhs => rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro ⟨p, _⟩ _
  apply Finset.sum_congr rfl
  intro σ _
  conv_rhs => rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro ⟨lengths, _⟩ _
  let F := fun (q : Fin p.1 → MaxwellParentIndex s) (τ : Equiv.Perm (Fin p.1))
    (u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i) =>
      maxwellOpenAssignedPhotonWick m L s (maxwellExternalLeftIndex s left right hs)
        (maxwellExternalRightIndex s left right hs) σ lengths p.1 q τ u
        ((p.1.factorial : ℂ)⁻¹ * ((Equiv.Perm.sign σ : ℤ) : ℂ)) ep em
  have hswap :
      (∑ u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i,
        ∑ q : Fin p.1 → MaxwellParentIndex s, ∑ τ : Equiv.Perm (Fin p.1), F q τ u) =
      ∑ τ : Equiv.Perm (Fin p.1), ∑ q : Fin p.1 → MaxwellParentIndex s,
        ∑ u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i,
          F q τ u := by
    calc
      _ = ∑ u, ∑ τ, ∑ q, F q τ u := by
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_comm]
      _ = ∑ τ, ∑ u, ∑ q, F q τ u := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro τ _
        rw [Finset.sum_comm]
  change (∑ u, ∑ q, ∑ τ, F q τ u) = _
  rw [hswap]
  apply Finset.sum_congr rfl
  intro τ _
  exact maxwell_open_external_assignment_sum m L s left right hs σ lengths p.1 τ
    ((p.1.factorial : ℂ)⁻¹ * ((Equiv.Perm.sign σ : ℤ) : ℂ)) ep em

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Open routing coefficient audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_open_external_assigned_wick,
    `UV.ExpandedFredholm.maxwell_open_external_assignment_sum,
    `UV.ExpandedFredholm.maxwell_parent_open_photon_coefficient_routing]
  for name in roots do
    unless env.contains name do throwError "Missing open routing coefficient root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved open routing coefficient axiom {dependency}"
  Lean.logInfo m!"Open routing coefficient roots passed: {roots.size}"
  Lean.logInfo m!"Open routing coefficient namespace audit passed: {names.length}"
  Lean.logInfo m!"Open routing coefficient transitive axioms: {state.axioms.toList}"
