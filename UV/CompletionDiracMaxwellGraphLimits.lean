import UV.CompletionDiracMaxwellPhotonGraphBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Lean.Util.CollectAxioms

/-! Removal of the actual charged-momentum cutoff in a complete graph.

The charged ports determine the photon transfer at every vertex. The
resulting equivalence identifies the unrestricted matter tuple sum with
the consistent-routing sum already bounded from the physical vertices.
The whole positional Wick word may include fixed external photons.

The same literal Poisson factors are continuous in the common depth.
The order-3I inverse moment therefore supplies one integrable majorant
for the signed graph and all componentwise carrier cutoffs. Finite
external-mode membership restrictions disappear eventually, rather
than becoming an extra hypothesis on the limiting source.
-/

noncomputable section
open MeasureTheory Filter Matrix Set
open UV.ChargedDirichlet
open scoped Topology ENNReal

namespace UV.ExpandedFredholm

def maxwellGraphMatterRoutingEquiv {I E : ℕ} (g : MaxwellGraphIncidence I E) :
    (Fin I → MaxwellMomentum) ≃ Routing g.inPort g.outPort (fun _ _ => True) where
  toFun := maxwellGraphRoutingOfMatter g
  invFun := Routing.matter
  left_inv _ := rfl
  right_inv _ := matter_injective rfl

def maxwellMarkedGraphTupleAmplitude {I E : ℕ} {β : Type*}
    (g : MaxwellGraphIncidence I E) (m L : ℝ) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (p : β → MaxwellMomentum) (η : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β)))
    (q : Fin I → MaxwellMomentum) : ℂ :=
  maxwellMarkedGraphPairingAmplitude g m L K a b μ p η P
    (maxwellGraphRoutingOfMatter g q)

theorem maxwell_marked_graph_tuple_absolute_sum {I E : ℕ} {β : Type*} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (g : MaxwellGraphIncidence I E) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (p : β → MaxwellMomentum) (η : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β))) :
    (∑' q : Fin I → MaxwellMomentum,
      ENNReal.ofReal ‖maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q‖) < ⊤ := by
  have he := (maxwellGraphMatterRoutingEquiv g).tsum_eq
    (fun r => ENNReal.ofReal ‖maxwellMarkedGraphPairingAmplitude g m L K a b μ p η P r‖)
  change (∑' q, ENNReal.ofReal ‖maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q‖) = _ at he
  rw [he]
  exact maxwell_marked_graph_absolute_sum hm hL g K a b μ p η P (fun _ _ => True)

theorem maxwell_marked_graph_tuple_norm_summable {I E : ℕ} {β : Type*} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (g : MaxwellGraphIncidence I E) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (p : β → MaxwellMomentum) (η : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β))) :
    Summable (fun q : Fin I → MaxwellMomentum =>
      ‖maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q‖) := by
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
    ENNReal.summable_toReal
      (maxwell_marked_graph_tuple_absolute_sum hm hL g K a b μ p η P).ne

theorem maxwell_marked_graph_tuple_summable {I E : ℕ} {β : Type*} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (g : MaxwellGraphIncidence I E) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (p : β → MaxwellMomentum) (η : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β))) :
    Summable (maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P) :=
  (maxwell_marked_graph_tuple_norm_summable hm hL g K a b μ p η P).of_norm

theorem maxwell_marked_graph_cutoff_tendsto {I E : ℕ} {β : Type*} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (g : MaxwellGraphIncidence I E) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (p : β → MaxwellMomentum) (η : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β))) :
    Tendsto (fun s : Finset MaxwellMomentum =>
      ∑ q ∈ maxwellMatterTupleCutoff I s,
        maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q)
      atTop (𝓝 (∑' q, maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q)) :=
  (maxwell_marked_graph_tuple_summable hm hL g K a b μ p η P).hasSum.comp
    (maxwell_matter_tuple_cutoff_cofinal I)

theorem maxwell_marked_graph_absolute_tail_tendsto {I E : ℕ} {β : Type*} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (g : MaxwellGraphIncidence I E) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (p : β → MaxwellMomentum) (η : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β))) :
    Tendsto (fun s : Finset MaxwellMomentum =>
      (∑' q, ‖maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q‖) -
        ∑ q ∈ maxwellMatterTupleCutoff I s,
          ‖maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q‖)
      atTop (𝓝 0) := by
  have h := (maxwell_marked_graph_tuple_norm_summable hm hL g K a b μ p η P).hasSum.comp
    (maxwell_matter_tuple_cutoff_cofinal I)
  simpa only [Function.comp_apply, sub_self] using
    (tendsto_const_nhds (x := ∑' q, ‖maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q‖)).sub h

/-- Every additional finite carrier restriction outside the retained
tuple box has the same absolute error bound. -/
theorem maxwell_marked_graph_uniform_tail_bound {I E : ℕ} {β : Type*} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (g : MaxwellGraphIncidence I E) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (p : β → MaxwellMomentum) (η : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β)))
    (s : Finset MaxwellMomentum) (T : Finset (Fin I → MaxwellMomentum))
    (hT : ∀ q ∈ T, q ∉ maxwellMatterTupleCutoff I s) :
    ‖∑ q ∈ T, maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q‖ ≤
      (∑' q, ‖maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q‖) -
        ∑ q ∈ maxwellMatterTupleCutoff I s,
          ‖maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q‖ := by
  classical
  have hs := maxwell_marked_graph_tuple_norm_summable hm hL g K a b μ p η P
  have hd : Disjoint (maxwellMatterTupleCutoff I s) T :=
    Finset.disjoint_left.mpr fun q hq hqT => hT q hqT hq
  have hb := hs.sum_le_tsum ((maxwellMatterTupleCutoff I s) ∪ T)
    (fun _ _ => norm_nonneg _)
  rw [Finset.sum_union hd] at hb
  exact (norm_sum_le T _).trans (by linarith)

theorem maxwell_marked_graph_tuple_shared_depth {I E : ℕ} {β : Type*} {m : ℝ}
    (hm : 0 < m) (g : MaxwellGraphIncidence I E) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (p : β → MaxwellMomentum) (η : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β)))
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * I)) ∂ν) < ⊤) :
    (∫⁻ L in Ioi (0 : ℝ), ∑' q : Fin I → MaxwellMomentum,
      ENNReal.ofReal ‖maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q‖ ∂ν) < ⊤ := by
  have he (L : ℝ) :
      (∑' q, ENNReal.ofReal ‖maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q‖) =
        ∑' r : Routing g.inPort g.outPort (fun _ _ => True),
          ENNReal.ofReal ‖maxwellMarkedGraphPairingAmplitude g m L K a b μ p η P r‖ :=
    (maxwellGraphMatterRoutingEquiv g).tsum_eq (fun r => ENNReal.ofReal ‖maxwellMarkedGraphPairingAmplitude g m L K a b μ p η P r‖)
  simp_rw [he]
  exact maxwell_marked_graph_shared_depth hm g K a b μ p η P (fun _ _ => True) ν moment

theorem maxwell_marked_graph_tuple_continuous_depth {I E : ℕ} {β : Type*}
    (g : MaxwellGraphIncidence I E) (m : ℝ) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (p : β → MaxwellMomentum) (η : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β)))
    (q : Fin I → MaxwellMomentum) :
    Continuous (fun L : ℝ => maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q) := by
  unfold maxwellMarkedGraphTupleAmplitude maxwellMarkedGraphPairingAmplitude
    maxwellGraphVertexProduct maxwellGraphRoutingOfMatter
  apply Continuous.mul _ continuous_const
  apply Continuous.mul continuous_const
  apply continuous_finset_prod
  intro v _
  unfold maxwellDiracVertexCoefficient maxwellPoisson
  fun_prop

def maxwellMarkedGraphDepthBound {I E : ℕ} {β : Type*}
    (g : MaxwellGraphIncidence I E) (m L : ℝ) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (p : β → MaxwellMomentum) (η : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β))) : ℝ :=
  (∑' q, ENNReal.ofReal ‖maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q‖).toReal

theorem maxwell_marked_graph_depth_bound_eq_norm_sum {I E : ℕ} {β : Type*}
    (g : MaxwellGraphIncidence I E) (m L : ℝ) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (p : β → MaxwellMomentum) (η : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β))) :
    maxwellMarkedGraphDepthBound g m L K a b μ p η P =
      ∑' q, ‖maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q‖ := by
  unfold maxwellMarkedGraphDepthBound
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (norm_nonneg _)]

theorem maxwell_marked_graph_depth_bound_integrable {I E : ℕ} {β : Type*} {m : ℝ}
    (hm : 0 < m) (g : MaxwellGraphIncidence I E) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (p : β → MaxwellMomentum) (η : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β)))
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * I)) ∂ν) < ⊤) :
    IntegrableOn (fun L => maxwellMarkedGraphDepthBound g m L K a b μ p η P) (Ioi 0) ν := by
  apply integrable_toReal_of_lintegral_ne_top
  · exact (Measurable.ennreal_tsum fun q =>
      (maxwell_marked_graph_tuple_continuous_depth g m K a b μ p η P q).norm.measurable.ennreal_ofReal).aemeasurable
  · exact (maxwell_marked_graph_tuple_shared_depth hm g K a b μ p η P ν moment).ne

theorem maxwell_marked_graph_cutoff_depth_integrable {I E : ℕ} {β : Type*} {m : ℝ}
    (hm : 0 < m) (g : MaxwellGraphIncidence I E) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (p : β → MaxwellMomentum) (η : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β)))
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * I)) ∂ν) < ⊤)
    (s : Finset MaxwellMomentum) :
    IntegrableOn (fun L => ∑ q ∈ maxwellMatterTupleCutoff I s,
      maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q) (Ioi 0) ν := by
  apply (maxwell_marked_graph_depth_bound_integrable hm g K a b μ p η P ν moment).mono'
  · exact (continuous_finset_sum _ fun q _ =>
      maxwell_marked_graph_tuple_continuous_depth g m K a b μ p η P q).stronglyMeasurable.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    rw [maxwell_marked_graph_depth_bound_eq_norm_sum]
    exact (norm_sum_le _ _).trans
      ((maxwell_marked_graph_tuple_norm_summable hm hL g K a b μ p η P).sum_le_tsum _
        (fun _ _ => norm_nonneg _))

theorem maxwell_marked_graph_depth_integrable {I E : ℕ} {β : Type*} {m : ℝ}
    (hm : 0 < m) (g : MaxwellGraphIncidence I E) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (p : β → MaxwellMomentum) (η : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β)))
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * I)) ∂ν) < ⊤) :
    IntegrableOn (fun L => ∑' q,
      maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q) (Ioi 0) ν := by
  apply (maxwell_marked_graph_depth_bound_integrable hm g K a b μ p η P ν moment).mono'
  · apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset MaxwellMomentum))
      (fun s => (continuous_finset_sum _ fun q _ =>
        maxwell_marked_graph_tuple_continuous_depth g m K a b μ p η P q).stronglyMeasurable.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    exact maxwell_marked_graph_cutoff_tendsto hm hL g K a b μ p η P
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    rw [maxwell_marked_graph_depth_bound_eq_norm_sum]
    exact norm_tsum_le_tsum_norm (maxwell_marked_graph_tuple_norm_summable hm hL g K a b μ p η P)

/-- The same depth is integrated once for the full graph. No product of
separately averaged components is substituted for this common average. -/
theorem maxwell_marked_graph_cutoff_depth_tendsto {I E : ℕ} {β : Type*} {m : ℝ}
    (hm : 0 < m) (g : MaxwellGraphIncidence I E) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (p : β → MaxwellMomentum) (η : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β)))
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * I)) ∂ν) < ⊤) :
    Tendsto (fun s : Finset MaxwellMomentum => ∫ L in Ioi (0 : ℝ),
      ∑ q ∈ maxwellMatterTupleCutoff I s,
        maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q ∂ν)
      atTop (𝓝 (∫ L in Ioi (0 : ℝ),
        ∑' q, maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q ∂ν)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun L => maxwellMarkedGraphDepthBound g m L K a b μ p η P)
  · exact Eventually.of_forall fun s => (continuous_finset_sum _ fun q _ =>
      maxwell_marked_graph_tuple_continuous_depth g m K a b μ p η P q).stronglyMeasurable.aestronglyMeasurable
  · apply Eventually.of_forall
    intro s
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    rw [maxwell_marked_graph_depth_bound_eq_norm_sum]
    exact (norm_sum_le _ _).trans
      ((maxwell_marked_graph_tuple_norm_summable hm hL g K a b μ p η P).sum_le_tsum _
        (fun _ _ => norm_nonneg _))
  · exact maxwell_marked_graph_depth_bound_integrable hm g K a b μ p η P ν moment
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    exact maxwell_marked_graph_cutoff_tendsto hm hL g K a b μ p η P

/-- Selector membership factors for any fixed finite external carrier
support are eventually one along the ordinary cutoff net. -/
theorem maxwell_fixed_support_cutoff_eventually {α : Type*}
    (t : Finset MaxwellMomentum) (F : Finset MaxwellMomentum → α) (zeroValue : α) :
    (fun s => if t ⊆ s then F s else zeroValue) =ᶠ[atTop] F := by
  filter_upwards [eventually_ge_atTop t] with s hs
  exact if_pos hs

theorem maxwell_marked_graph_supported_cutoff_tendsto {I E : ℕ} {β : Type*} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (g : MaxwellGraphIncidence I E) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (p : β → MaxwellMomentum) (η : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β))) (t : Finset MaxwellMomentum) :
    Tendsto (fun s : Finset MaxwellMomentum => if t ⊆ s then
      ∑ q ∈ maxwellMatterTupleCutoff I s,
        maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q else 0)
      atTop (𝓝 (∑' q, maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q)) := by
  exact (maxwell_marked_graph_cutoff_tendsto hm hL g K a b μ p η P).congr'
    (maxwell_fixed_support_cutoff_eventually t _ 0).symm

theorem maxwell_marked_graph_supported_depth_tendsto {I E : ℕ} {β : Type*} {m : ℝ}
    (hm : 0 < m) (g : MaxwellGraphIncidence I E) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (p : β → MaxwellMomentum) (η : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β)))
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * I)) ∂ν) < ⊤)
    (t : Finset MaxwellMomentum) :
    Tendsto (fun s : Finset MaxwellMomentum => if t ⊆ s then
      ∫ L in Ioi (0 : ℝ), ∑ q ∈ maxwellMatterTupleCutoff I s,
        maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q ∂ν else 0)
      atTop (𝓝 (∫ L in Ioi (0 : ℝ),
        ∑' q, maxwellMarkedGraphTupleAmplitude g m L K a b μ p η P q ∂ν)) := by
  exact (maxwell_marked_graph_cutoff_depth_tendsto hm g K a b μ p η P ν moment).congr'
    (maxwell_fixed_support_cutoff_eventually t _ 0).symm

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Marked Maxwell graph-limit audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_marked_graph_tuple_absolute_sum,
    `UV.ExpandedFredholm.maxwell_marked_graph_tuple_norm_summable,
    `UV.ExpandedFredholm.maxwell_marked_graph_tuple_summable,
    `UV.ExpandedFredholm.maxwell_marked_graph_cutoff_tendsto,
    `UV.ExpandedFredholm.maxwell_marked_graph_absolute_tail_tendsto,
    `UV.ExpandedFredholm.maxwell_marked_graph_uniform_tail_bound,
    `UV.ExpandedFredholm.maxwell_marked_graph_tuple_shared_depth,
    `UV.ExpandedFredholm.maxwell_marked_graph_tuple_continuous_depth,
    `UV.ExpandedFredholm.maxwell_marked_graph_depth_bound_eq_norm_sum,
    `UV.ExpandedFredholm.maxwell_marked_graph_depth_bound_integrable,
    `UV.ExpandedFredholm.maxwell_marked_graph_cutoff_depth_integrable,
    `UV.ExpandedFredholm.maxwell_marked_graph_depth_integrable,
    `UV.ExpandedFredholm.maxwell_marked_graph_cutoff_depth_tendsto,
    `UV.ExpandedFredholm.maxwell_fixed_support_cutoff_eventually,
    `UV.ExpandedFredholm.maxwell_marked_graph_supported_cutoff_tendsto,
    `UV.ExpandedFredholm.maxwell_marked_graph_supported_depth_tendsto]
  for name in roots do
    unless env.contains name do throwError "Missing marked Maxwell graph-limit root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved marked Maxwell graph-limit axiom {dependency}"
  Lean.logInfo m!"Marked Maxwell graph-limit roots passed: {roots.size}"
  Lean.logInfo m!"Marked Maxwell graph-limit namespace audit passed: {names.length}"
  Lean.logInfo m!"Marked Maxwell graph-limit transitive axioms: {state.axioms.toList}"
