import UV.CompletionDiracMaxwellOpenGraphs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.EquivFin
import Lean.Util.CollectAxioms

/-! Actual open-path incidences and a joint Maxwell Wick transport.

A positive-length path with k+1 vertices has k internal charged lines
and one fixed incoming/outgoing pair. The two incidence equivalences
are derived by deleting its last and first vertex respectively.
The Gaussian theorem below applies once to the complete vertex set;
it preserves photon contractions between different components.
-/

noncomputable section
open Matrix MeasureTheory
open UV.ChargedDirichlet UV.MarkedRoot.OrderedAction

namespace UV.ExpandedFredholm

private def maxwellOptionPathPort (k : ℕ) : Option (Fin k) ≃ Fin k ⊕ Fin 1 :=
  (Equiv.optionEquivSumPUnit.{0, 0} (Fin k)).trans
    (Equiv.sumCongr (Equiv.refl (Fin k)) (Equiv.ofUnique PUnit (Fin 1)))

def maxwellOpenPathIncoming (k : ℕ) : Fin (k + 1) ≃ Fin k ⊕ Fin 1 :=
  (finSuccEquivLast (n := k)).trans (maxwellOptionPathPort k)

def maxwellOpenPathOutgoing (k : ℕ) : Fin (k + 1) ≃ Fin k ⊕ Fin 1 :=
  (finSuccEquiv k).trans (maxwellOptionPathPort k)

@[simp] theorem maxwell_open_path_incoming_internal {k : ℕ} (i : Fin k) :
    maxwellOpenPathIncoming k i.castSucc = Sum.inl i := by
  simp [maxwellOpenPathIncoming, maxwellOptionPathPort]

@[simp] theorem maxwell_open_path_incoming_external (k : ℕ) :
    maxwellOpenPathIncoming k (Fin.last k) = Sum.inr 0 := by
  simp [maxwellOpenPathIncoming, maxwellOptionPathPort, Equiv.ofUnique]

@[simp] theorem maxwell_open_path_outgoing_external (k : ℕ) :
    maxwellOpenPathOutgoing k 0 = Sum.inr 0 := by
  simp [maxwellOpenPathOutgoing, maxwellOptionPathPort, Equiv.ofUnique]

@[simp] theorem maxwell_open_path_outgoing_internal {k : ℕ} (i : Fin k) :
    maxwellOpenPathOutgoing k i.succ = Sum.inl i := by
  simp [maxwellOpenPathOutgoing, maxwellOptionPathPort]

def maxwellSinglePathIncidence (k : ℕ) (incomingMomentum outgoingMomentum : MaxwellMomentum) :
    MaxwellGraphIncidence k 1 where
  incoming := maxwellOpenPathIncoming k
  outgoing := maxwellOpenPathOutgoing k
  incomingExternal := fun _ => incomingMomentum
  outgoingExternal := fun _ => outgoingMomentum

def maxwellOpenMomentumWord {k : ℕ} (q : Fin k → MaxwellMomentum)
    (incomingMomentum outgoingMomentum : MaxwellMomentum) : Fin (k + 2) → MaxwellMomentum :=
  Fin.cons outgoingMomentum (Fin.snoc q incomingMomentum)

theorem maxwell_path_incoming_momentum {k : ℕ} (q : Fin k → MaxwellMomentum)
    (incomingMomentum outgoingMomentum : MaxwellMomentum) (v : Fin (k + 1)) :
    portValue q ((maxwellSinglePathIncidence k incomingMomentum outgoingMomentum).inPort v) =
      maxwellOpenMomentumWord q incomingMomentum outgoingMomentum v.succ := by
  refine Fin.lastCases ?_ (fun i => ?_) v
  · simp [maxwellSinglePathIncidence, MaxwellGraphIncidence.inPort,
      portValue, maxwellOpenMomentumWord]
  · simp [maxwellSinglePathIncidence, MaxwellGraphIncidence.inPort,
      portValue, maxwellOpenMomentumWord]

theorem maxwell_path_outgoing_momentum {k : ℕ} (q : Fin k → MaxwellMomentum)
    (incomingMomentum outgoingMomentum : MaxwellMomentum) (v : Fin (k + 1)) :
    portValue q ((maxwellSinglePathIncidence k incomingMomentum outgoingMomentum).outPort v) =
      maxwellOpenMomentumWord q incomingMomentum outgoingMomentum v.castSucc := by
  refine Fin.cases ?_ (fun i => ?_) v
  · simp [maxwellSinglePathIncidence, MaxwellGraphIncidence.outPort,
      portValue, maxwellOpenMomentumWord]
  · simp [maxwellSinglePathIncidence, MaxwellGraphIncidence.outPort,
      portValue, maxwellOpenMomentumWord, Fin.castSucc_succ]

/-- The constructed incidence reads exactly the adjacent charged
momenta in the ordered path word. -/
theorem maxwell_path_vertex_product {k : ℕ} (m L : ℝ)
    (q : Fin k → MaxwellMomentum) (incomingMomentum outgoingMomentum : MaxwellMomentum)
    (a b μ : Fin (k + 1) → Fin 4) :
    maxwellGraphVertexProduct (maxwellSinglePathIncidence k incomingMomentum outgoingMomentum)
      m L q a b μ =
      ∏ v : Fin (k + 1), maxwellDiracVertexCoefficient m L
        (maxwellOpenMomentumWord q incomingMomentum outgoingMomentum v.castSucc, a v)
        (maxwellOpenMomentumWord q incomingMomentum outgoingMomentum v.succ, b v) (μ v) := by
  unfold maxwellGraphVertexProduct
  apply Finset.prod_congr rfl
  intro v _
  rw [maxwell_path_outgoing_momentum, maxwell_path_incoming_momentum]

/-- One common enumeration of the actual vertex set, used on both
sides of the incidence. -/
def maxwellPortVertexEnumeration {V J T : Type*} [Fintype V] [Fintype J] [Fintype T]
    (incoming : V ≃ J ⊕ T) : V ≃ Fin (Fintype.card J + Fintype.card T) :=
  Fintype.equivFinOfCardEq (by
    simpa only [Fintype.card_sum] using Fintype.card_congr incoming)

def maxwellEnumeratedIncidence {V J T : Type*} [Fintype V] [Fintype J] [Fintype T]
    (incoming outgoing : V ≃ J ⊕ T)
    (incomingMomentum outgoingMomentum : T → MaxwellMomentum) :
    MaxwellGraphIncidence (Fintype.card J) (Fintype.card T) where
  incoming := ((maxwellPortVertexEnumeration incoming).symm.trans incoming).trans
    (Equiv.sumCongr (Fintype.equivFin J) (Fintype.equivFin T))
  outgoing := ((maxwellPortVertexEnumeration incoming).symm.trans outgoing).trans
    (Equiv.sumCongr (Fintype.equivFin J) (Fintype.equivFin T))
  incomingExternal := incomingMomentum ∘ (Fintype.equivFin T).symm
  outgoingExternal := outgoingMomentum ∘ (Fintype.equivFin T).symm

theorem maxwell_enumerated_incoming_value {V J T : Type*}
    [Fintype V] [Fintype J] [Fintype T] (incoming outgoing : V ≃ J ⊕ T)
    (incomingMomentum outgoingMomentum : T → MaxwellMomentum)
    (q : J → MaxwellMomentum) (v : V) :
    portValue (q ∘ (Fintype.equivFin J).symm)
      ((maxwellEnumeratedIncidence incoming outgoing incomingMomentum outgoingMomentum).inPort
        (maxwellPortVertexEnumeration incoming v)) =
      Sum.elim q incomingMomentum (incoming v) := by
  cases h : incoming v <;>
    simp [maxwellEnumeratedIncidence, MaxwellGraphIncidence.inPort,
      portValue, Function.comp_def, h]

theorem maxwell_enumerated_outgoing_value {V J T : Type*}
    [Fintype V] [Fintype J] [Fintype T] (incoming outgoing : V ≃ J ⊕ T)
    (incomingMomentum outgoingMomentum : T → MaxwellMomentum)
    (q : J → MaxwellMomentum) (v : V) :
    portValue (q ∘ (Fintype.equivFin J).symm)
      ((maxwellEnumeratedIncidence incoming outgoing incomingMomentum outgoingMomentum).outPort
        (maxwellPortVertexEnumeration incoming v)) =
      Sum.elim q outgoingMomentum (outgoing v) := by
  cases h : outgoing v <;>
    simp [maxwellEnumeratedIncidence, MaxwellGraphIncidence.outPort,
      portValue, Function.comp_def, h]

def maxwellPathFamilyIncoming {T : Type*} (internalLength : T → ℕ) :
    (Σ t, Fin (internalLength t + 1)) ≃ (Σ t, Fin (internalLength t)) ⊕ T :=
  ((Equiv.sigmaCongrRight fun t => maxwellOpenPathIncoming (internalLength t)).trans
    (Equiv.sigmaSumDistrib (fun t => Fin (internalLength t)) (fun _ => Fin 1))).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaUnique T (fun _ => Fin 1)))

def maxwellPathFamilyOutgoing {T : Type*} (internalLength : T → ℕ) :
    (Σ t, Fin (internalLength t + 1)) ≃ (Σ t, Fin (internalLength t)) ⊕ T :=
  ((Equiv.sigmaCongrRight fun t => maxwellOpenPathOutgoing (internalLength t)).trans
    (Equiv.sigmaSumDistrib (fun t => Fin (internalLength t)) (fun _ => Fin 1))).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaUnique T (fun _ => Fin 1)))

@[simp] theorem maxwell_family_incoming_internal {T : Type*} (d : T → ℕ)
    (t : T) (i : Fin (d t)) :
    maxwellPathFamilyIncoming d ⟨t, i.castSucc⟩ = Sum.inl ⟨t, i⟩ := by
  simp [maxwellPathFamilyIncoming, Equiv.sigmaSumDistrib]

@[simp] theorem maxwell_family_incoming_external {T : Type*} (d : T → ℕ) (t : T) :
    maxwellPathFamilyIncoming d ⟨t, Fin.last (d t)⟩ = Sum.inr t := by
  simp [maxwellPathFamilyIncoming, Equiv.sigmaSumDistrib]

@[simp] theorem maxwell_family_outgoing_internal {T : Type*} (d : T → ℕ)
    (t : T) (i : Fin (d t)) :
    maxwellPathFamilyOutgoing d ⟨t, i.succ⟩ = Sum.inl ⟨t, i⟩ := by
  simp [maxwellPathFamilyOutgoing, Equiv.sigmaSumDistrib]

@[simp] theorem maxwell_family_outgoing_external {T : Type*} (d : T → ℕ) (t : T) :
    maxwellPathFamilyOutgoing d ⟨t, 0⟩ = Sum.inr t := by
  simp [maxwellPathFamilyOutgoing, Equiv.sigmaSumDistrib]

/-- The source's vertex/internal-line/active-path count follows
from the actual endpoint-deletion bijection. -/
theorem maxwell_path_family_cardinality {T : Type*} [Fintype T] (d : T → ℕ) :
    Fintype.card (Σ t, Fin (d t + 1)) =
      Fintype.card (Σ t, Fin (d t)) + Fintype.card T := by
  simpa only [Fintype.card_sum] using Fintype.card_congr (maxwellPathFamilyIncoming d)

def maxwellClosedPathsIncoming {C T : Type*} (d : T → ℕ) :
    (C ⊕ (Σ t, Fin (d t + 1))) ≃ (C ⊕ (Σ t, Fin (d t))) ⊕ T :=
  (Equiv.sumCongr (Equiv.refl C) (maxwellPathFamilyIncoming d)).trans
    (Equiv.sumAssoc C (Σ t, Fin (d t)) T).symm

def maxwellClosedPathsOutgoing {C T : Type*} (d : T → ℕ) (σ : Equiv.Perm C) :
    (C ⊕ (Σ t, Fin (d t + 1))) ≃ (C ⊕ (Σ t, Fin (d t))) ⊕ T :=
  (Equiv.sumCongr σ (maxwellPathFamilyOutgoing d)).trans
    (Equiv.sumAssoc C (Σ t, Fin (d t)) T).symm

/-- Closed permutation cycles and all active open paths share one
literal incidence and hence one joint Wick vertex set. -/
def maxwellClosedPathsIncidence {C T : Type*} [Fintype C] [Fintype T]
    (d : T → ℕ) (σ : Equiv.Perm C)
    (incomingMomentum outgoingMomentum : T → MaxwellMomentum) :
    MaxwellGraphIncidence (Fintype.card (C ⊕ (Σ t, Fin (d t)))) (Fintype.card T) :=
  maxwellEnumeratedIncidence (maxwellClosedPathsIncoming d)
    (maxwellClosedPathsOutgoing d σ) incomingMomentum outgoingMomentum

@[simp] theorem maxwell_closed_paths_incoming_closed {C T : Type*} (d : T → ℕ) (c : C) :
    maxwellClosedPathsIncoming d (Sum.inl c) = Sum.inl (Sum.inl c) := by
  simp [maxwellClosedPathsIncoming]

@[simp] theorem maxwell_closed_paths_outgoing_closed {C T : Type*} (d : T → ℕ)
    (σ : Equiv.Perm C) (c : C) :
    maxwellClosedPathsOutgoing d σ (Sum.inl c) = Sum.inl (Sum.inl (σ c)) := by
  simp [maxwellClosedPathsOutgoing]

@[simp] theorem maxwell_closed_paths_incoming_path {C T : Type*} (d : T → ℕ)
    (t : T) (i : Fin (d t)) :
    maxwellClosedPathsIncoming (C := C) d (Sum.inr ⟨t, i.castSucc⟩) =
      Sum.inl (Sum.inr ⟨t, i⟩) := by
  simp [maxwellClosedPathsIncoming]

@[simp] theorem maxwell_closed_paths_outgoing_path {C T : Type*} (d : T → ℕ)
    (σ : Equiv.Perm C) (t : T) (i : Fin (d t)) :
    maxwellClosedPathsOutgoing d σ (Sum.inr ⟨t, i.succ⟩) =
      Sum.inl (Sum.inr ⟨t, i⟩) := by
  simp [maxwellClosedPathsOutgoing]

@[simp] theorem maxwell_closed_paths_incoming_endpoint {C T : Type*} (d : T → ℕ) (t : T) :
    maxwellClosedPathsIncoming (C := C) d (Sum.inr ⟨t, Fin.last (d t)⟩) = Sum.inr t := by
  simp [maxwellClosedPathsIncoming]

@[simp] theorem maxwell_closed_paths_outgoing_endpoint {C T : Type*} (d : T → ℕ)
    (σ : Equiv.Perm C) (t : T) :
    maxwellClosedPathsOutgoing d σ (Sum.inr ⟨t, 0⟩) = Sum.inr t := by
  simp [maxwellClosedPathsOutgoing]

theorem maxwell_closed_paths_incoming_word {C T : Type*} (d : T → ℕ)
    (q : C ⊕ (Σ t, Fin (d t)) → MaxwellMomentum)
    (incomingMomentum outgoingMomentum : T → MaxwellMomentum)
    (t : T) (v : Fin (d t + 1)) :
    Sum.elim q incomingMomentum
      (maxwellClosedPathsIncoming d (Sum.inr ⟨t, v⟩)) =
      maxwellOpenMomentumWord (fun i => q (Sum.inr ⟨t, i⟩))
        (incomingMomentum t) (outgoingMomentum t) v.succ := by
  refine Fin.lastCases ?_ (fun i => ?_) v
  · simp [maxwellOpenMomentumWord]
  · simp [maxwellOpenMomentumWord]

theorem maxwell_closed_paths_outgoing_word {C T : Type*} (d : T → ℕ)
    (σ : Equiv.Perm C) (q : C ⊕ (Σ t, Fin (d t)) → MaxwellMomentum)
    (incomingMomentum outgoingMomentum : T → MaxwellMomentum)
    (t : T) (v : Fin (d t + 1)) :
    Sum.elim q outgoingMomentum
      (maxwellClosedPathsOutgoing d σ (Sum.inr ⟨t, v⟩)) =
      maxwellOpenMomentumWord (fun i => q (Sum.inr ⟨t, i⟩))
        (incomingMomentum t) (outgoingMomentum t) v.castSucc := by
  refine Fin.cases ?_ (fun i => ?_) v
  · simp [maxwellOpenMomentumWord]
  · simp [maxwellOpenMomentumWord, Fin.castSucc_succ]

/-- Photon routing is constructed from the actual charged ports. -/
def maxwellGraphRoutingOfMatter {I E : ℕ} (g : MaxwellGraphIncidence I E)
    (q : Fin I → MaxwellMomentum) : Routing g.inPort g.outPort (fun _ _ => True) where
  matter := q
  photon := fun v => portValue q (g.outPort v) - portValue q (g.inPort v)
  balance := fun _ => rfl
  compatible := True.intro

def maxwellGraphGaussianProduct {I E : ℕ} (g : MaxwellGraphIncidence I E)
    (m L : ℝ) (K : ℂ) (q : Fin I → MaxwellMomentum)
    (a b : Fin (I + E) → Fin 4) (ω : MaxwellGaussianSample) : ℂ :=
  K * ∏ v, maxwellFiniteVertex
    (fun v => portValue q (g.outPort v) - portValue q (g.inPort v))
    (fun v => maxwellDiracVertexCoefficient m L
      (portValue q (g.outPort v), a v) (portValue q (g.inPort v), b v)) ω v

/-- Reindexing the literal complete vertex product preserves it
pointwise in the same Gaussian sample. -/
theorem maxwell_enumerated_gaussian_product {V J T : Type*}
    [Fintype V] [Fintype J] [Fintype T] (incoming outgoing : V ≃ J ⊕ T)
    (incomingMomentum outgoingMomentum : T → MaxwellMomentum)
    (m L : ℝ) (K : ℂ) (q : J → MaxwellMomentum) (a b : V → Fin 4)
    (ω : MaxwellGaussianSample) :
    maxwellGraphGaussianProduct
      (maxwellEnumeratedIncidence incoming outgoing incomingMomentum outgoingMomentum)
      m L K (q ∘ (Fintype.equivFin J).symm)
      (a ∘ (maxwellPortVertexEnumeration incoming).symm)
      (b ∘ (maxwellPortVertexEnumeration incoming).symm) ω =
      K * ∏ v : V, maxwellFiniteVertex
        (fun v => Sum.elim q outgoingMomentum (outgoing v) -
          Sum.elim q incomingMomentum (incoming v))
        (fun v => maxwellDiracVertexCoefficient m L
          (Sum.elim q outgoingMomentum (outgoing v), a v)
          (Sum.elim q incomingMomentum (incoming v), b v)) ω v := by
  unfold maxwellGraphGaussianProduct
  congr 1
  rw [← Equiv.prod_comp (maxwellPortVertexEnumeration incoming)]
  apply Finset.prod_congr rfl
  intro v _
  simp only [maxwellFiniteVertex, maxwell_enumerated_outgoing_value,
    maxwell_enumerated_incoming_value, Function.comp_apply, Equiv.symm_apply_apply]

/-- One Wick expansion for the entire physical vertex set. The
positional matching list retains all multiplicities and all
cross-component photon contractions. -/
theorem maxwell_graph_incidence_joint_wick {I E : ℕ} (g : MaxwellGraphIncidence I E)
    (m L : ℝ) (K : ℂ) (q : Fin I → MaxwellMomentum)
    (a b : Fin (I + E) → Fin 4) :
    Integrable (maxwellGraphGaussianProduct g m L K q a b) maxwellGaussianMeasure ∧
      (∫ ω, maxwellGraphGaussianProduct g m L K q a b ω ∂maxwellGaussianMeasure) =
        ∑ μ : Fin (I + E) → Fin 4,
          ((UV.CurvatureWick.matchings
            (Finset.univ.toList : List (Fin (I + E))).length
            (Finset.univ.toList : List (Fin (I + E)))).map fun P =>
              maxwellGraphPairingAmplitude g m L K a b μ P
                (maxwellGraphRoutingOfMatter g q)).sum := by
  classical
  let p := fun v => portValue q (g.outPort v) - portValue q (g.inPort v)
  let c := fun v => maxwellDiracVertexCoefficient m L
    (portValue q (g.outPort v), a v) (portValue q (g.inPort v), b v)
  have h := maxwell_finite_vertex_product_wick p c
  refine ⟨h.1.const_mul K, ?_⟩
  change (∫ ω, K * ∏ v, maxwellFiniteVertex p c ω v ∂maxwellGaussianMeasure) = _
  rw [integral_const_mul, h.2]
  simp only [maxwellFiniteVertexWick, Finset.mul_sum, pairingSum,
    maxwellGraphPairingAmplitude, maxwellGraphVertexProduct,
    maxwellGraphRoutingOfMatter, p, c, List.sum_map_mul_left, mul_assoc]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext μ
  simp

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Open incidence audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_open_path_incoming_internal,
    `UV.ExpandedFredholm.maxwell_open_path_incoming_external,
    `UV.ExpandedFredholm.maxwell_open_path_outgoing_external,
    `UV.ExpandedFredholm.maxwell_open_path_outgoing_internal,
    `UV.ExpandedFredholm.maxwell_path_incoming_momentum,
    `UV.ExpandedFredholm.maxwell_path_outgoing_momentum,
    `UV.ExpandedFredholm.maxwell_path_vertex_product,
    `UV.ExpandedFredholm.maxwell_enumerated_incoming_value,
    `UV.ExpandedFredholm.maxwell_enumerated_outgoing_value,
    `UV.ExpandedFredholm.maxwell_path_family_cardinality,
    `UV.ExpandedFredholm.maxwell_closed_paths_incoming_closed,
    `UV.ExpandedFredholm.maxwell_closed_paths_outgoing_closed,
    `UV.ExpandedFredholm.maxwell_closed_paths_incoming_path,
    `UV.ExpandedFredholm.maxwell_closed_paths_outgoing_path,
    `UV.ExpandedFredholm.maxwell_closed_paths_incoming_endpoint,
    `UV.ExpandedFredholm.maxwell_closed_paths_outgoing_endpoint,
    `UV.ExpandedFredholm.maxwell_closed_paths_incoming_word,
    `UV.ExpandedFredholm.maxwell_closed_paths_outgoing_word,
    `UV.ExpandedFredholm.maxwell_enumerated_gaussian_product,
    `UV.ExpandedFredholm.maxwell_graph_incidence_joint_wick]
  for name in roots do
    unless env.contains name do throwError "Missing open incidence root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved open incidence axiom {dependency}"
  Lean.logInfo m!"Open incidence roots passed: {roots.size}"
  Lean.logInfo m!"Open incidence namespace audit passed: {names.length}"
  Lean.logInfo m!"Open incidence transitive axioms: {state.axioms.toList}"
