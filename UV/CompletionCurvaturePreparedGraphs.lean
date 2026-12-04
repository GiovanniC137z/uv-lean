import UV.CompletionWeightedRadialRadiusLaw
import UV.CompletionDiracMaxwellClosedDepth
import UV.CompletionDiracMaxwellPhotonDepth
import UV.CompletionDiracMaxwellOpenLimits
import Lean.Util.CollectAxioms

/-! Physical graph and fixed-source coefficient estimates after charged
curvature preparation. The one common radius law below is constructed
from the original finite-action profiles and their actual ground states.
All inverse moments required by the graph bounds are derived upstream.

These are coefficientwise conclusions. They make no finite-coupling
entireness assertion for the geometry-averaged source.
-/

noncomputable section
open MeasureTheory Set Filter
open UV.ChargedDirichlet UV.FurtherCurvatureLine
open UV.ExpandedFredholm
open scoped Topology ENNReal

namespace UV.WeightedRadialSource.MeasurableGroundFamily

variable {Ω : Type*} [MeasurableSpace Ω] {referenceMeasure : Measure Ω} [IsFiniteMeasure referenceMeasure] {c : ℝ}
variable (D : MeasurableGroundFamily referenceMeasure c) (hreferenceMeasure : referenceMeasure ≠ 0) (hc : 0 < c)
include hreferenceMeasure hc

theorem prepared_graph_absolute {I E : ℕ} {β : Type*} {m : ℝ}
    (hm : 0 < m) (g : MaxwellGraphIncidence I E) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (ep : β → MaxwellMomentum) (em : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β)))
    (ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop) :
    (∫⁻ L in Ioi (0 : ℝ), ∑' r : Routing g.inPort g.outPort ok,
      ENNReal.ofReal ‖maxwellMarkedGraphPairingAmplitude g m L K a b μ ep em P r‖
        ∂D.radiusLaw) < ⊤ := by
  letI := D.radiusLaw_probability hreferenceMeasure
  exact maxwell_marked_graph_shared_depth hm g K a b μ ep em P ok D.radiusLaw
    (D.radiusLaw_inverse_nat_finite hreferenceMeasure hc (3 * I))

theorem prepared_graph_weighted_absolute {I E : ℕ} {m s : ℝ}
    (hm : 0 < m) (hs : 0 ≤ s) (g : MaxwellGraphIncidence I E) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (P : List (Fin (I + E) × Fin (I + E)))
    (ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop) :
    (∫⁻ L in Ioi (0 : ℝ), ∑' r : Routing g.inPort g.outPort ok,
      ENNReal.ofReal ‖maxwellWeightedGraphAmplitude g s m L K a b μ P r‖ ∂D.radiusLaw) < ⊤ := by
  letI := D.radiusLaw_probability hreferenceMeasure
  exact maxwell_weighted_graph_shared_depth hm hs g K a b μ P ok D.radiusLaw
    (D.radiusLaw_inverse_finite hreferenceMeasure hc ((3 + s) * (I : ℝ))
      (mul_nonneg (by linarith) (Nat.cast_nonneg I)))

theorem prepared_graph_absolute_tail {I E : ℕ} {β : Type*} {m s : ℝ}
    (hm : 0 < m) (hs : 0 < s) (g : MaxwellGraphIncidence I E) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (ep : β → MaxwellMomentum) (em : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β)))
    (ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop) :
    Tendsto (fun R : ℝ => ∫⁻ L in Ioi (0 : ℝ),
      maxwellMarkedGraphMomentumTail g m L R K a b μ ep em P ok ∂D.radiusLaw)
      atTop (𝓝 0) := by
  letI := D.radiusLaw_probability hreferenceMeasure
  exact maxwell_marked_graph_tail_depth_tendsto_zero hm hs g K a b μ ep em P ok D.radiusLaw
    (D.radiusLaw_inverse_finite hreferenceMeasure hc ((3 + s) * (I : ℝ))
      (mul_nonneg (by linarith) (Nat.cast_nonneg I)))

theorem prepared_graph_cutoff_limit {I E : ℕ} {β : Type*} {m : ℝ}
    (hm : 0 < m) (g : MaxwellGraphIncidence I E) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (ep : β → MaxwellMomentum) (em : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β))) :
    Tendsto (fun s : Finset MaxwellMomentum => ∫ L in Ioi (0 : ℝ),
      ∑ q ∈ maxwellMatterTupleCutoff I s,
        maxwellMarkedGraphTupleAmplitude g m L K a b μ ep em P q ∂D.radiusLaw)
      atTop (𝓝 (∫ L in Ioi (0 : ℝ),
        ∑' q, maxwellMarkedGraphTupleAmplitude g m L K a b μ ep em P q ∂D.radiusLaw)) := by
  letI := D.radiusLaw_probability hreferenceMeasure
  exact maxwell_marked_graph_cutoff_depth_tendsto hm g K a b μ ep em P D.radiusLaw
    (D.radiusLaw_inverse_nat_finite hreferenceMeasure hc (3 * I))

theorem prepared_closed_coefficient_integrable {m : ℝ} (hm : 0 < m) (n : ℕ) :
    IntegrableOn (fun L => maxwellClosedGraphCoefficient m L n) (Ioi 0) D.radiusLaw := by
  letI := D.radiusLaw_probability hreferenceMeasure
  exact maxwell_closed_coefficient_depth_integrable hm n D.radiusLaw
    (D.radiusLaw_inverse_nat_finite hreferenceMeasure hc (3 * n))

theorem prepared_closed_coefficient_cutoff_limit {m : ℝ} (hm : 0 < m) (n : ℕ) :
    Tendsto (fun s : Finset MaxwellMomentum => ∫ L in Ioi (0 : ℝ),
      (maxwellDiracFiniteGraphPolynomial m L (maxwellFullSpinCutoff s)).coeff n ∂D.radiusLaw)
      atTop (𝓝 (∫ L in Ioi (0 : ℝ), maxwellClosedGraphCoefficient m L n ∂D.radiusLaw)) := by
  letI := D.radiusLaw_probability hreferenceMeasure
  exact maxwell_closed_coefficient_cutoff_depth_tendsto hm n D.radiusLaw
    (D.radiusLaw_inverse_nat_finite hreferenceMeasure hc (3 * n))

theorem prepared_photon_source_coefficient_integrable {β : Type*} [Fintype β]
    {m : ℝ} (hm : 0 < m) (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ) :
    IntegrableOn (maxwellPhotonDepthTaylorCoefficient hm ep em n) (Ioi 0) D.radiusLaw := by
  letI := D.radiusLaw_probability hreferenceMeasure
  exact maxwell_photon_source_coefficient_depth_integrable hm ep em n D.radiusLaw
    (D.radiusLaw_inverse_nat_finite hreferenceMeasure hc (3 * n))

theorem prepared_photon_source_coefficient_cutoff_limit {β : Type*} [Fintype β]
    {m : ℝ} (hm : 0 < m) (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ) :
    Tendsto (fun s : Finset MaxwellMomentum => ∫ L in Ioi (0 : ℝ),
      maxwellPhotonDepthCutoffTaylorCoefficient hm ep em n s L ∂D.radiusLaw)
      atTop (𝓝 (∫ L in Ioi (0 : ℝ), maxwellPhotonDepthTaylorCoefficient hm ep em n L ∂D.radiusLaw)) := by
  letI := D.radiusLaw_probability hreferenceMeasure
  exact maxwell_photon_source_coefficient_cutoff_depth_tendsto hm ep em n D.radiusLaw
    (D.radiusLaw_inverse_nat_finite hreferenceMeasure hc (3 * n))

theorem prepared_open_coefficient_integrable {r β : Type*}
    [Fintype r] [DecidableEq r] [Fintype β] {m : ℝ} (hm : 0 < m)
    (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    IntegrableOn (fun L => maxwellExternalOpenCoefficient m L left right k ep em)
      (Ioi 0) D.radiusLaw := by
  letI := D.radiusLaw_probability hreferenceMeasure
  exact maxwell_open_coefficient_depth_integrable hm left right k ep em D.radiusLaw
    (fun d => D.radiusLaw_inverse_nat_finite hreferenceMeasure hc (3 * maxwellOpenLayoutInternalCount d.1))

theorem prepared_open_source_coefficient_cutoff_limit {r β : Type*}
    [Fintype r] [DecidableEq r] [Fintype β] {m : ℝ} (hm : 0 < m)
    (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    Tendsto (fun s : Finset MaxwellMomentum => ∫ L in Ioi (0 : ℝ),
      maxwellParentFixedOpenPhotonCoefficient m L s left right k ep em ∂D.radiusLaw)
      atTop (𝓝 (∫ L in Ioi (0 : ℝ),
        maxwellExternalOpenCoefficient m L left right k ep em ∂D.radiusLaw)) := by
  letI := D.radiusLaw_probability hreferenceMeasure
  exact maxwell_parent_open_photon_coefficient_depth_tendsto hm left right k ep em D.radiusLaw
    (fun d => D.radiusLaw_inverse_nat_finite hreferenceMeasure hc (3 * maxwellOpenLayoutInternalCount d.1))

end UV.WeightedRadialSource.MeasurableGroundFamily

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Curvature-prepared graph audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadialSource.MeasurableGroundFamily.prepared_graph_absolute,
    `UV.WeightedRadialSource.MeasurableGroundFamily.prepared_graph_weighted_absolute,
    `UV.WeightedRadialSource.MeasurableGroundFamily.prepared_graph_absolute_tail,
    `UV.WeightedRadialSource.MeasurableGroundFamily.prepared_graph_cutoff_limit,
    `UV.WeightedRadialSource.MeasurableGroundFamily.prepared_closed_coefficient_integrable,
    `UV.WeightedRadialSource.MeasurableGroundFamily.prepared_closed_coefficient_cutoff_limit,
    `UV.WeightedRadialSource.MeasurableGroundFamily.prepared_photon_source_coefficient_integrable,
    `UV.WeightedRadialSource.MeasurableGroundFamily.prepared_photon_source_coefficient_cutoff_limit,
    `UV.WeightedRadialSource.MeasurableGroundFamily.prepared_open_coefficient_integrable,
    `UV.WeightedRadialSource.MeasurableGroundFamily.prepared_open_source_coefficient_cutoff_limit]
  for name in roots do
    unless env.contains name do throwError "Missing curvature-prepared graph root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.WeightedRadialSource).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionCurvaturePreparedGraphs"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved curvature-prepared graph axiom {dependency}"
  Lean.logInfo m!"Curvature-prepared graph roots passed: {roots.size}"
  Lean.logInfo m!"Curvature-prepared graph namespace audit passed: {names.length}"
  Lean.logInfo m!"Curvature-prepared graph transitive axioms: {state.axioms.toList}"
