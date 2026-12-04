import UV.CompletionDiracMaxwellOpenRouting
import Mathlib.Data.List.OfFn
import Lean.Util.CollectAxioms

/-! Actual fixed-source coefficients after removal of the matter cutoff.

The finite index below retains every allocation, permutation, spin,
polarization and positional Wick matching. In particular, indexing the
matching list by positions preserves repeated entries. The finite source
coefficient is identified with the corresponding finite momentum boxes
before any limit is taken. The graphwise absolute bounds then remove the
cutoff at fixed depth and under one common positive-depth measure.
-/

set_option synthInstance.maxSize 4096

noncomputable section
open Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace UV.ExpandedFredholm

variable {r β : Type*} [Fintype r] [DecidableEq r] [Fintype β]

abbrev MaxwellOpenGraphLayout (r : Type*) [Fintype r] [DecidableEq r] (k : ℕ) :=
  Σ p : Finset.antidiagonal k, Σ _σ : Equiv.Perm r,
    Σ lengths : Finset.finsuppAntidiag (Finset.univ : Finset r) p.val.2,
      Σ _τ : Equiv.Perm (Fin p.val.1),
        (maxwellOpenActivePaths lengths.val → Fin 4) ×
          (MaxwellOpenLineIndex p.val.1 lengths.val → Fin 4)

abbrev maxwellOpenLayoutInternalCount {k : ℕ} (d : MaxwellOpenGraphLayout r k) : ℕ :=
  Fintype.card (MaxwellOpenLineIndex d.1.val.1 d.2.2.1.val)

abbrev maxwellOpenLayoutVertexCount {k : ℕ} (d : MaxwellOpenGraphLayout r k) : ℕ :=
  maxwellOpenLayoutInternalCount d +
    Fintype.card (maxwellOpenActivePaths d.2.2.1.val)

def maxwellOpenLayoutPairings {k : ℕ} (d : MaxwellOpenGraphLayout r k) :
    List (List ((Fin (maxwellOpenLayoutVertexCount d) ⊕ β) ×
      (Fin (maxwellOpenLayoutVertexCount d) ⊕ β))) :=
  UV.CurvatureWick.matchings
    (Finset.univ.toList : List (Fin (maxwellOpenLayoutVertexCount d) ⊕ β)).length
    (Finset.univ.toList : List (Fin (maxwellOpenLayoutVertexCount d) ⊕ β))

abbrev MaxwellOpenGraphIndex (r β : Type*) [Fintype r] [DecidableEq r] [Fintype β]
    (k : ℕ) :=
  Σ d : MaxwellOpenGraphLayout r k,
    (Fin (maxwellOpenLayoutVertexCount d) → Fin 4) ×
      Fin (maxwellOpenLayoutPairings (β := β) d).length

def maxwellExternalOpenIndexedAmplitude (m L : ℝ)
    (left right : r → MaxwellMomentum × Fin 4) {k : ℕ}
    (d : MaxwellOpenGraphIndex r β k) (ep : β → MaxwellMomentum) (em : β → Fin 4)
    (q : Fin (maxwellOpenLayoutInternalCount d.1) → MaxwellMomentum) : ℂ :=
  maxwellMarkedGraphTupleAmplitude
    (maxwellExternalOpenIncidence d.1.1.val.1 d.1.2.2.1.val left right
      d.1.2.1 d.1.2.2.2.1)
    m L
    (maxwellExternalOpenConstant m left right d.1.2.1 d.1.2.2.1.val d.1.1.val.1
      d.1.2.2.2.1 d.1.2.2.2.2.1
      ((d.1.1.val.1.factorial : ℂ)⁻¹ * ((Equiv.Perm.sign d.1.2.1 : ℤ) : ℂ)))
    (maxwellExternalOpenOutSpin d.1.1.val.1 d.1.2.2.1.val left d.1.2.1
      d.1.2.2.2.1 d.1.2.2.2.2.2)
    (maxwellExternalOpenInSpin d.1.1.val.1 d.1.2.2.1.val
      d.1.2.2.2.2.1 d.1.2.2.2.2.2)
    d.2.1 ep em (maxwellOpenLayoutPairings d.1)[d.2.2.val] q

def maxwellExternalOpenCoefficient (m L : ℝ)
    (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) : ℂ := by
  classical
  exact ∑ d : MaxwellOpenGraphIndex r β k,
    ∑' q, maxwellExternalOpenIndexedAmplitude m L left right d ep em q

def maxwellParentFixedOpenPhotonCoefficient (m L : ℝ) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) : ℂ :=
  if hs : maxwellExternalEndpointSupport left right ⊆ s then
    (maxwellParentOpenPhotonPolynomial m L s
      (maxwellFixedModeReadout s (maxwellExternalLeftIndex s left right hs))
      (maxwellFixedModeInjection s (maxwellExternalRightIndex s left right hs)) ep em).coeff k
  else 0

omit [Fintype r] [DecidableEq r] [Fintype β] in
private theorem open_list_sum_index {α : Type*} (l : List α) (f : α → ℂ) :
    (∑ i : Fin l.length, f l[i.val]) = (l.map f).sum := by
  rw [← List.sum_ofFn, List.ofFn_getElem_eq_map]

omit [Fintype r] [DecidableEq r] [Fintype β] in
private theorem open_cutoff_choice_commute {Q U A : Type*} [Fintype U]
    (s : Finset Q) (l : List A) (F : Q → U → A → ℂ) :
    (∑ q ∈ s, ∑ u : U, (l.map fun P => F q u P).sum) =
      ∑ u : U, ∑ z : Fin l.length, ∑ q ∈ s, F q u l[z.val] := by
  classical
  simp_rw [← open_list_sum_index]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  exact Finset.sum_comm

/-- This reindexing retains positional matching multiplicities, even
when two positions carry the same matching value. -/
theorem maxwell_open_coefficient_cutoff_indexed (m L : ℝ) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    maxwellExternalOpenCoefficientCutoff m L s left right k ep em =
      ∑ d : MaxwellOpenGraphIndex r β k,
        ∑ q ∈ maxwellMatterTupleCutoff (maxwellOpenLayoutInternalCount d.1) s,
          maxwellExternalOpenIndexedAmplitude m L left right d ep em q := by
  classical
  unfold maxwellExternalOpenCoefficientCutoff maxwellExternalOpenOrderCutoff
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type,
    maxwellExternalOpenIndexedAmplitude, maxwellOpenLayoutPairings]
  conv_lhs => rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro ⟨p, _⟩ _
  apply Finset.sum_congr rfl
  intro σ _
  conv_lhs => rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro ⟨lengths, _⟩ _
  apply Finset.sum_congr rfl
  intro τ _
  apply Finset.sum_congr rfl
  intro terminal _
  apply Finset.sum_congr rfl
  intro a _
  unfold maxwellExternalOpenTupleWick
  exact open_cutoff_choice_commute _ _ _

theorem maxwell_open_indexed_graph_summable {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (left right : r → MaxwellMomentum × Fin 4) {k : ℕ}
    (d : MaxwellOpenGraphIndex r β k) (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    Summable (fun q => ‖maxwellExternalOpenIndexedAmplitude m L left right d ep em q‖) := by
  unfold maxwellExternalOpenIndexedAmplitude
  exact maxwell_marked_graph_tuple_norm_summable hm hL _ _ _ _ _ _ _ _

theorem maxwell_open_indexed_graph_cutoff_tendsto {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (left right : r → MaxwellMomentum × Fin 4) {k : ℕ}
    (d : MaxwellOpenGraphIndex r β k) (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    Tendsto (fun s : Finset MaxwellMomentum =>
      ∑ q ∈ maxwellMatterTupleCutoff (maxwellOpenLayoutInternalCount d.1) s,
        maxwellExternalOpenIndexedAmplitude m L left right d ep em q)
      atTop (𝓝 (∑' q, maxwellExternalOpenIndexedAmplitude m L left right d ep em q)) := by
  unfold maxwellExternalOpenIndexedAmplitude
  exact maxwell_marked_graph_cutoff_tendsto hm hL _ _ _ _ _ _ _ _

/-- The whole expected fixed-source coefficient, with its finite
closed and open graph choices, has this unrestricted momentum limit. -/
theorem maxwell_parent_open_photon_coefficient_tendsto {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    Tendsto (fun s : Finset MaxwellMomentum =>
      maxwellParentFixedOpenPhotonCoefficient m L s left right k ep em)
      atTop (𝓝 (maxwellExternalOpenCoefficient m L left right k ep em)) := by
  classical
  have hlimit : Tendsto (fun s : Finset MaxwellMomentum =>
      ∑ d : MaxwellOpenGraphIndex r β k,
        ∑ q ∈ maxwellMatterTupleCutoff (maxwellOpenLayoutInternalCount d.1) s,
          maxwellExternalOpenIndexedAmplitude m L left right d ep em q)
      atTop (𝓝 (maxwellExternalOpenCoefficient m L left right k ep em)) := by
    unfold maxwellExternalOpenCoefficient
    exact tendsto_finset_sum _ fun d _ =>
      maxwell_open_indexed_graph_cutoff_tendsto hm hL left right d ep em
  apply hlimit.congr'
  filter_upwards [eventually_ge_atTop (maxwellExternalEndpointSupport left right)] with s hs
  change maxwellExternalEndpointSupport left right ⊆ s at hs
  rw [maxwellParentFixedOpenPhotonCoefficient, dif_pos hs,
    maxwell_parent_open_photon_coefficient_routing hm hL s left right hs,
    maxwell_open_coefficient_cutoff_indexed]

theorem maxwell_open_indexed_graph_depth_integrable {m : ℝ} (hm : 0 < m)
    (left right : r → MaxwellMomentum × Fin 4) {k : ℕ}
    (d : MaxwellOpenGraphIndex r β k) (ep : β → MaxwellMomentum) (em : β → Fin 4)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1,
      ENNReal.ofReal ((L⁻¹) ^ (3 * maxwellOpenLayoutInternalCount d.1)) ∂ν) < ⊤) :
    IntegrableOn (fun L => ∑' q,
      maxwellExternalOpenIndexedAmplitude m L left right d ep em q) (Ioi 0) ν := by
  unfold maxwellExternalOpenIndexedAmplitude
  exact maxwell_marked_graph_depth_integrable hm _ _ _ _ _ _ _ _ ν moment

theorem maxwell_open_indexed_graph_cutoff_depth_integrable {m : ℝ} (hm : 0 < m)
    (left right : r → MaxwellMomentum × Fin 4) {k : ℕ}
    (d : MaxwellOpenGraphIndex r β k) (ep : β → MaxwellMomentum) (em : β → Fin 4)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1,
      ENNReal.ofReal ((L⁻¹) ^ (3 * maxwellOpenLayoutInternalCount d.1)) ∂ν) < ⊤)
    (s : Finset MaxwellMomentum) :
    IntegrableOn (fun L =>
      ∑ q ∈ maxwellMatterTupleCutoff (maxwellOpenLayoutInternalCount d.1) s,
        maxwellExternalOpenIndexedAmplitude m L left right d ep em q) (Ioi 0) ν := by
  unfold maxwellExternalOpenIndexedAmplitude
  exact maxwell_marked_graph_cutoff_depth_integrable hm _ _ _ _ _ _ _ _ ν moment s

theorem maxwell_open_indexed_graph_cutoff_depth_tendsto {m : ℝ} (hm : 0 < m)
    (left right : r → MaxwellMomentum × Fin 4) {k : ℕ}
    (d : MaxwellOpenGraphIndex r β k) (ep : β → MaxwellMomentum) (em : β → Fin 4)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1,
      ENNReal.ofReal ((L⁻¹) ^ (3 * maxwellOpenLayoutInternalCount d.1)) ∂ν) < ⊤) :
    Tendsto (fun s : Finset MaxwellMomentum => ∫ L in Ioi (0 : ℝ),
      ∑ q ∈ maxwellMatterTupleCutoff (maxwellOpenLayoutInternalCount d.1) s,
        maxwellExternalOpenIndexedAmplitude m L left right d ep em q ∂ν)
      atTop (𝓝 (∫ L in Ioi (0 : ℝ),
        ∑' q, maxwellExternalOpenIndexedAmplitude m L left right d ep em q ∂ν)) := by
  unfold maxwellExternalOpenIndexedAmplitude
  exact maxwell_marked_graph_cutoff_depth_tendsto hm _ _ _ _ _ _ _ _ ν moment

/-- A separate sharp moment for each of the finitely many graphs is
enough; an all-inverse-moment law supplies these immediately. -/
theorem maxwell_open_coefficient_depth_integrable {m : ℝ} (hm : 0 < m)
    (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moments : ∀ d : MaxwellOpenGraphIndex r β k,
      (∫⁻ L in Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((L⁻¹) ^ (3 * maxwellOpenLayoutInternalCount d.1)) ∂ν) < ⊤) :
    IntegrableOn (fun L => maxwellExternalOpenCoefficient m L left right k ep em)
      (Ioi 0) ν := by
  classical
  exact integrable_finset_sum _ fun d _ =>
    maxwell_open_indexed_graph_depth_integrable hm left right d ep em ν (moments d)

theorem maxwell_parent_open_photon_coefficient_depth_integrable {m : ℝ} (hm : 0 < m)
    (s : Finset MaxwellMomentum) (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moments : ∀ d : MaxwellOpenGraphIndex r β k,
      (∫⁻ L in Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((L⁻¹) ^ (3 * maxwellOpenLayoutInternalCount d.1)) ∂ν) < ⊤) :
    IntegrableOn (fun L => maxwellParentFixedOpenPhotonCoefficient m L s left right k ep em)
      (Ioi 0) ν := by
  classical
  by_cases hs : maxwellExternalEndpointSupport left right ⊆ s
  · have h := integrable_finset_sum (Finset.univ : Finset (MaxwellOpenGraphIndex r β k))
      (fun d _ => maxwell_open_indexed_graph_cutoff_depth_integrable hm left right d ep em
        ν (moments d) s)
    apply h.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    rw [maxwellParentFixedOpenPhotonCoefficient, dif_pos hs,
      maxwell_parent_open_photon_coefficient_routing hm hL s left right hs,
      maxwell_open_coefficient_cutoff_indexed]
  · simpa only [maxwellParentFixedOpenPhotonCoefficient, dif_neg hs] using
      (integrable_zero ℝ ℂ (ν.restrict (Ioi 0)) : Integrable
        (fun _ : ℝ => (0 : ℂ)) (ν.restrict (Ioi 0)))

/-- The actual source coefficient may be averaged over its single
shared depth before removing the carrier cutoff. -/
theorem maxwell_parent_open_photon_coefficient_depth_tendsto {m : ℝ} (hm : 0 < m)
    (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moments : ∀ d : MaxwellOpenGraphIndex r β k,
      (∫⁻ L in Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((L⁻¹) ^ (3 * maxwellOpenLayoutInternalCount d.1)) ∂ν) < ⊤) :
    Tendsto (fun s : Finset MaxwellMomentum => ∫ L in Ioi (0 : ℝ),
      maxwellParentFixedOpenPhotonCoefficient m L s left right k ep em ∂ν)
      atTop (𝓝 (∫ L in Ioi (0 : ℝ),
        maxwellExternalOpenCoefficient m L left right k ep em ∂ν)) := by
  classical
  have hfinite (s : Finset MaxwellMomentum) :
      (∫ L in Ioi (0 : ℝ), ∑ d : MaxwellOpenGraphIndex r β k,
        ∑ q ∈ maxwellMatterTupleCutoff (maxwellOpenLayoutInternalCount d.1) s,
          maxwellExternalOpenIndexedAmplitude m L left right d ep em q ∂ν) =
      ∑ d : MaxwellOpenGraphIndex r β k, ∫ L in Ioi (0 : ℝ),
        ∑ q ∈ maxwellMatterTupleCutoff (maxwellOpenLayoutInternalCount d.1) s,
          maxwellExternalOpenIndexedAmplitude m L left right d ep em q ∂ν :=
    integral_finset_sum _ fun d _ =>
      maxwell_open_indexed_graph_cutoff_depth_integrable hm left right d ep em ν (moments d) s
  have hfull : (∫ L in Ioi (0 : ℝ),
      maxwellExternalOpenCoefficient m L left right k ep em ∂ν) =
      ∑ d : MaxwellOpenGraphIndex r β k, ∫ L in Ioi (0 : ℝ),
        ∑' q, maxwellExternalOpenIndexedAmplitude m L left right d ep em q ∂ν :=
    integral_finset_sum _ fun d _ =>
      maxwell_open_indexed_graph_depth_integrable hm left right d ep em ν (moments d)
  have hlimit : Tendsto (fun s : Finset MaxwellMomentum => ∫ L in Ioi (0 : ℝ),
      ∑ d : MaxwellOpenGraphIndex r β k,
        ∑ q ∈ maxwellMatterTupleCutoff (maxwellOpenLayoutInternalCount d.1) s,
          maxwellExternalOpenIndexedAmplitude m L left right d ep em q ∂ν)
      atTop (𝓝 (∫ L in Ioi (0 : ℝ),
        maxwellExternalOpenCoefficient m L left right k ep em ∂ν)) := by
    simp only [hfinite, hfull]
    exact tendsto_finset_sum _ fun d _ =>
      maxwell_open_indexed_graph_cutoff_depth_tendsto hm left right d ep em ν (moments d)
  apply hlimit.congr'
  filter_upwards [eventually_ge_atTop (maxwellExternalEndpointSupport left right)] with s hs
  change maxwellExternalEndpointSupport left right ⊆ s at hs
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
  rw [maxwellParentFixedOpenPhotonCoefficient, dif_pos hs,
    maxwell_parent_open_photon_coefficient_routing hm hL s left right hs,
    maxwell_open_coefficient_cutoff_indexed]

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Open source limit audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_open_coefficient_cutoff_indexed,
    `UV.ExpandedFredholm.maxwell_open_indexed_graph_summable,
    `UV.ExpandedFredholm.maxwell_open_indexed_graph_cutoff_tendsto,
    `UV.ExpandedFredholm.maxwell_parent_open_photon_coefficient_tendsto,
    `UV.ExpandedFredholm.maxwell_open_indexed_graph_depth_integrable,
    `UV.ExpandedFredholm.maxwell_open_indexed_graph_cutoff_depth_integrable,
    `UV.ExpandedFredholm.maxwell_open_indexed_graph_cutoff_depth_tendsto,
    `UV.ExpandedFredholm.maxwell_open_coefficient_depth_integrable,
    `UV.ExpandedFredholm.maxwell_parent_open_photon_coefficient_depth_integrable,
    `UV.ExpandedFredholm.maxwell_parent_open_photon_coefficient_depth_tendsto]
  for name in roots do
    unless env.contains name do throwError "Missing open source limit root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved open source limit axiom {dependency}"
  Lean.logInfo m!"Open source limit roots passed: {roots.size}"
  Lean.logInfo m!"Open source limit namespace audit passed: {names.length}"
  Lean.logInfo m!"Open source limit transitive axioms: {state.axioms.toList}"
