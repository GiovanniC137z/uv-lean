import UV.CompletionDiracMaxwellOpenCoefficients
import UV.CompletionDiracMaxwellGraphLimits
import Lean.Util.CollectAxioms

/-! Fixed external modes and the ordinary charged cutoff net.

External modes are data on the full Fourier-spin lattice. Once a carrier
cutoff contains their finite support, their embeddings give the literal
finite readout and injection matrices. Free paths and terminal propagators
then equal explicit constants independent of the cutoff and common depth.
The internal assignment equivalence leaves fixed spin maps and the exact
componentwise momentum box used by the unrestricted graph limit.
-/

noncomputable section
open Matrix Filter
open scoped Topology

namespace UV.ExpandedFredholm

variable {r : Type*} [Fintype r]

def maxwellExternalEndpointSupport
    (left right : r → MaxwellMomentum × Fin 4) : Finset MaxwellMomentum :=
  Finset.univ.image (fun i => (left i).1) ∪ Finset.univ.image (fun i => (right i).1)

theorem maxwell_external_left_mem_support
    (left right : r → MaxwellMomentum × Fin 4) (i : r) :
    (left i).1 ∈ maxwellExternalEndpointSupport left right :=
  Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

theorem maxwell_external_right_mem_support
    (left right : r → MaxwellMomentum × Fin 4) (i : r) :
    (right i).1 ∈ maxwellExternalEndpointSupport left right :=
  Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

def maxwellExternalLeftIndex (s : Finset MaxwellMomentum)
    (left right : r → MaxwellMomentum × Fin 4)
    (hs : maxwellExternalEndpointSupport left right ⊆ s) : r → MaxwellParentIndex s :=
  fun i => ((left i).2, ⟨(left i).1, hs (maxwell_external_left_mem_support left right i)⟩)

def maxwellExternalRightIndex (s : Finset MaxwellMomentum)
    (left right : r → MaxwellMomentum × Fin 4)
    (hs : maxwellExternalEndpointSupport left right ⊆ s) : r → MaxwellParentIndex s :=
  fun i => ((right i).2, ⟨(right i).1, hs (maxwell_external_right_mem_support left right i)⟩)

theorem maxwell_external_endpoint_support_eventually
    (left right : r → MaxwellMomentum × Fin 4) :
    ∀ᶠ s : Finset MaxwellMomentum in atTop, maxwellExternalEndpointSupport left right ⊆ s :=
  eventually_ge_atTop _

omit [Fintype r] in
def maxwellExternalFreeKernel (m : ℝ) (left right : r → MaxwellMomentum × Fin 4)
    (a b : r) : ℂ :=
  if (left a).1 = (right b).1 then
    freeDiracPropagator m (maxwellMomentum (left a).1) (left a).2 (right b).2 else 0

/-- The zero-interaction path is the exact free propagator at fixed
external momenta, including its momentum-matching condition. -/
theorem maxwell_external_free_endpoint (m : ℝ) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellMomentum × Fin 4)
    (hs : maxwellExternalEndpointSupport left right ⊆ s) (a b : r) :
    (maxwellFixedModeReadout s (maxwellExternalLeftIndex s left right hs) *
      maxwellParentFreeInverse m s *
      maxwellFixedModeInjection s (maxwellExternalRightIndex s left right hs)) a b =
      maxwellExternalFreeKernel m left right a b := by
  rw [maxwell_fixed_mode_free_endpoint]
  simp only [maxwellExternalLeftIndex, maxwellExternalRightIndex,
    maxwellExternalFreeKernel, Subtype.mk.injEq]

def maxwellExternalFreePathFactor (m : ℝ) (left right : r → MaxwellMomentum × Fin 4)
    (σ : Equiv.Perm r) (lengths : r → ℕ) : ℂ :=
  ∏ i : {i : r // lengths i = 0}, maxwellExternalFreeKernel m left right (σ i.val) i.val

theorem maxwell_external_free_path_factor (m : ℝ) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellMomentum × Fin 4)
    (hs : maxwellExternalEndpointSupport left right ⊆ s)
    (σ : Equiv.Perm r) (lengths : r → ℕ) :
    maxwellOpenFreePathFactor m s
      (maxwellFixedModeReadout s (maxwellExternalLeftIndex s left right hs))
      (maxwellFixedModeInjection s (maxwellExternalRightIndex s left right hs)) σ lengths =
      maxwellExternalFreePathFactor m left right σ lengths := by
  unfold maxwellOpenFreePathFactor maxwellExternalFreePathFactor
  exact Finset.prod_congr rfl fun i _ => maxwell_external_free_endpoint m s left right hs _ _

def maxwellExternalOpenConstant (m : ℝ) (left right : r → MaxwellMomentum × Fin 4)
    (σ : Equiv.Perm r) (lengths : r → ℕ) (j : ℕ) (τ : Equiv.Perm (Fin j))
    (β : maxwellOpenActivePaths lengths → Fin 4) (K₀ : ℂ) : ℂ :=
  K₀ * (((Equiv.Perm.sign τ : ℤ) : ℂ) * Complex.I ^ j) *
    maxwellExternalFreePathFactor m left right σ lengths *
    ∏ i : maxwellOpenActivePaths lengths, (-Complex.I) ^ lengths i.val *
      freeDiracPropagator m (maxwellMomentum (right i.val).1) (β i) (right i.val).2

/-- Every sign, phase, free zero-length path and terminal free inverse
is retained. This literal constant has no cutoff or depth dependence. -/
theorem maxwell_external_assignment_constant (m : ℝ) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellMomentum × Fin 4)
    (hs : maxwellExternalEndpointSupport left right ⊆ s)
    (σ : Equiv.Perm r) (lengths : r → ℕ) (j : ℕ) (τ : Equiv.Perm (Fin j))
    (β : maxwellOpenActivePaths lengths → Fin 4)
    (a : MaxwellOpenLineIndex j lengths → Fin 4) (p : MaxwellOpenLineIndex j lengths → s)
    (K₀ : ℂ) :
    maxwellOpenAssignedConstant m s (maxwellExternalLeftIndex s left right hs)
      (maxwellExternalRightIndex s left right hs) σ lengths j τ
      ((maxwellOpenAssignmentEquiv s j lengths).symm (β, (a, p))).2 K₀ =
      maxwellExternalOpenConstant m left right σ lengths j τ β K₀ := by
  rw [maxwell_open_assignment_constant, maxwell_external_free_path_factor]
  rfl

def maxwellExternalOpenIncidence (j : ℕ) (lengths : r → ℕ)
    (left right : r → MaxwellMomentum × Fin 4)
    (σ : Equiv.Perm r) (τ : Equiv.Perm (Fin j)) :
    MaxwellGraphIncidence (Fintype.card (MaxwellOpenLineIndex j lengths))
      (Fintype.card (maxwellOpenActivePaths lengths)) :=
  maxwellClosedPathsIncidence
    (fun i : maxwellOpenActivePaths lengths => lengths i.val - 1) τ
    (fun i => (right i.val).1) (fun i => (left (σ i.val)).1)

theorem maxwell_external_assignment_incidence (s : Finset MaxwellMomentum)
    (left right : r → MaxwellMomentum × Fin 4)
    (hs : maxwellExternalEndpointSupport left right ⊆ s)
    (j : ℕ) (lengths : r → ℕ) (σ : Equiv.Perm r) (τ : Equiv.Perm (Fin j)) :
    maxwellOpenAssignedIncidence s j lengths (maxwellExternalLeftIndex s left right hs)
      (maxwellExternalRightIndex s left right hs) σ τ =
      maxwellExternalOpenIncidence j lengths left right σ τ := rfl

def maxwellExternalOpenOutSpin (j : ℕ) (lengths : r → ℕ)
    (left : r → MaxwellMomentum × Fin 4) (σ : Equiv.Perm r) (τ : Equiv.Perm (Fin j))
    (a : MaxwellOpenLineIndex j lengths → Fin 4) :
    Fin (Fintype.card (MaxwellOpenLineIndex j lengths) +
      Fintype.card (maxwellOpenActivePaths lengths)) → Fin 4 :=
  (fun v => Sum.elim a (fun i => (left (σ i.val)).2)
    (maxwellClosedPathsOutgoing
      (fun i : maxwellOpenActivePaths lengths => lengths i.val - 1) τ v)) ∘
    (maxwellOpenCanonicalVertices j lengths).symm

def maxwellExternalOpenInSpin (j : ℕ) (lengths : r → ℕ)
    (β : maxwellOpenActivePaths lengths → Fin 4)
    (a : MaxwellOpenLineIndex j lengths → Fin 4) :
    Fin (Fintype.card (MaxwellOpenLineIndex j lengths) +
      Fintype.card (maxwellOpenActivePaths lengths)) → Fin 4 :=
  (fun v => Sum.elim a β
    (maxwellClosedPathsIncoming
      (C := Fin j) (fun i : maxwellOpenActivePaths lengths => lengths i.val - 1) v)) ∘
    (maxwellOpenCanonicalVertices j lengths).symm

theorem maxwell_external_assignment_out_spin (s : Finset MaxwellMomentum)
    (left right : r → MaxwellMomentum × Fin 4)
    (hs : maxwellExternalEndpointSupport left right ⊆ s)
    (j : ℕ) (lengths : r → ℕ) (σ : Equiv.Perm r) (τ : Equiv.Perm (Fin j))
    (β : maxwellOpenActivePaths lengths → Fin 4)
    (a : MaxwellOpenLineIndex j lengths → Fin 4) (p : MaxwellOpenLineIndex j lengths → s) :
    maxwellOpenAssignedOutSpin s j lengths
      ((maxwellOpenAssignmentEquiv s j lengths).symm (β, (a, p))).1
      ((maxwellOpenAssignmentEquiv s j lengths).symm (β, (a, p))).2
      (maxwellExternalLeftIndex s left right hs) σ τ =
      maxwellExternalOpenOutSpin j lengths left σ τ a := by
  funext v
  simp only [maxwellOpenAssignedOutSpin, maxwellExternalOpenOutSpin,
    Function.comp_apply, maxwellOpenOutgoingIndex]
  cases h : maxwellClosedPathsOutgoing
      (fun i : maxwellOpenActivePaths lengths => lengths i.val - 1) τ
      ((maxwellOpenCanonicalVertices j lengths).symm v) with
  | inl i => simp only [Sum.elim_inl, maxwell_open_assignment_line]
  | inr i => rfl

theorem maxwell_external_assignment_in_spin (s : Finset MaxwellMomentum)
    (left right : r → MaxwellMomentum × Fin 4)
    (hs : maxwellExternalEndpointSupport left right ⊆ s)
    (j : ℕ) (lengths : r → ℕ)
    (β : maxwellOpenActivePaths lengths → Fin 4)
    (a : MaxwellOpenLineIndex j lengths → Fin 4) (p : MaxwellOpenLineIndex j lengths → s) :
    maxwellOpenAssignedInSpin s j lengths
      ((maxwellOpenAssignmentEquiv s j lengths).symm (β, (a, p))).1
      ((maxwellOpenAssignmentEquiv s j lengths).symm (β, (a, p))).2
      (maxwellExternalRightIndex s left right hs) =
      maxwellExternalOpenInSpin j lengths β a := by
  funext v
  simp only [maxwellOpenAssignedInSpin, maxwellExternalOpenInSpin,
    Function.comp_apply, maxwellOpenIncomingIndex]
  cases h : maxwellClosedPathsIncoming
      (C := Fin j) (fun i : maxwellOpenActivePaths lengths => lengths i.val - 1)
      ((maxwellOpenCanonicalVertices j lengths).symm v) with
  | inl i => simp only [Sum.elim_inl, maxwell_open_assignment_line]
  | inr i => rfl

omit [Fintype r] in
def maxwellCanonicalMomentumTupleEquiv (J : Type*) [Fintype J] (s : Finset MaxwellMomentum) :
    (J → s) ≃ ↥(maxwellMatterTupleCutoff (Fintype.card J) s) where
  toFun p := ⟨fun v => (p ((Fintype.equivFin J).symm v)).val,
    Fintype.mem_piFinset.mpr fun v => (p ((Fintype.equivFin J).symm v)).property⟩
  invFun q := fun i => ⟨q.val (Fintype.equivFin J i),
    Fintype.mem_piFinset.mp q.property (Fintype.equivFin J i)⟩
  left_inv p := by
    funext i
    apply Subtype.ext
    simp only [Equiv.symm_apply_apply]
  right_inv q := by
    apply Subtype.ext
    funext v
    simp only [Equiv.apply_symm_apply]

open scoped Classical in
omit [Fintype r] in
theorem maxwell_canonical_momentum_tuple_sum (J : Type*) [Fintype J]
    (s : Finset MaxwellMomentum) (F : (Fin (Fintype.card J) → MaxwellMomentum) → ℂ) :
    (∑ p : J → s, F ((fun i => (p i).val) ∘ (Fintype.equivFin J).symm)) =
      ∑ q ∈ maxwellMatterTupleCutoff (Fintype.card J) s, F q := by
  classical
  calc
    _ = ∑ q : ↥(maxwellMatterTupleCutoff (Fintype.card J) s), F q.val :=
      Fintype.sum_equiv (maxwellCanonicalMomentumTupleEquiv J s) _ _ (fun _ => rfl)
    _ = _ := Finset.sum_coe_sort _ _

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Fixed external endpoint audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_external_left_mem_support,
    `UV.ExpandedFredholm.maxwell_external_right_mem_support,
    `UV.ExpandedFredholm.maxwell_external_endpoint_support_eventually,
    `UV.ExpandedFredholm.maxwell_external_free_endpoint,
    `UV.ExpandedFredholm.maxwell_external_free_path_factor,
    `UV.ExpandedFredholm.maxwell_external_assignment_constant,
    `UV.ExpandedFredholm.maxwell_external_assignment_incidence,
    `UV.ExpandedFredholm.maxwell_external_assignment_out_spin,
    `UV.ExpandedFredholm.maxwell_external_assignment_in_spin,
    `UV.ExpandedFredholm.maxwell_canonical_momentum_tuple_sum]
  for name in roots do
    unless env.contains name do throwError "Missing fixed external endpoint root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved fixed external endpoint axiom {dependency}"
  Lean.logInfo m!"Fixed external endpoint roots passed: {roots.size}"
  Lean.logInfo m!"Fixed external endpoint namespace audit passed: {names.length}"
  Lean.logInfo m!"Fixed external endpoint transitive axioms: {state.axioms.toList}"
