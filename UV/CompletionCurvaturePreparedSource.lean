import UV.CompletionCurvaturePreparedGraphs
import UV.CompletionNeumannCurvatureOpenGraphs
import Lean.Util.CollectAxioms

/-! The constructed charged ground-state geometry law applied to the
literal local-curvature source. All required inverse moments are derived
from that same law. The last limit is written on the original joint
geometry/radius space, so the common preparation is integrated once. -/

set_option synthInstance.maxSize 4096

noncomputable section
open MeasureTheory Set Filter
open UV.ChargedDirichlet UV.FurtherCurvatureLine
open UV.ExpandedFredholm
open scoped Topology

namespace UV.WeightedRadialSource.MeasurableGroundFamily

variable {Ω : Type*} [MeasurableSpace Ω] {referenceMeasure : Measure Ω} [IsFiniteMeasure referenceMeasure] {c : ℝ}
variable (D : MeasurableGroundFamily referenceMeasure c)

theorem radiusLaw_restrict_positive : D.radiusLaw.restrict (Ioi (0 : ℝ)) = D.radiusLaw :=
  Measure.restrict_eq_self_of_ae_mem (D.radiusLaw_mem.mono fun _ h => h.1)

/-- Integration on the radius marginal is exactly one integral on the
original geometry/state law, with its already derived global partition. -/
theorem radius_source_integral_eq_joint (F : ℝ → ℂ)
    (hF : IntegrableOn F (Ioi 0) D.radiusLaw) :
    Integrable (fun p : Ω × ℝ => F p.2) D.jointLaw ∧
      (∫ L in Ioi (0 : ℝ), F L ∂D.radiusLaw) = ∫ p, F p.2 ∂D.jointLaw := by
  change Integrable F (D.radiusLaw.restrict (Ioi (0 : ℝ))) at hF
  rw [D.radiusLaw_restrict_positive] at hF
  constructor
  · exact hF.comp_aemeasurable measurable_snd.aemeasurable
  · rw [D.radiusLaw_restrict_positive]
    exact integral_map measurable_snd.aemeasurable hF.aestronglyMeasurable

variable (hreferenceMeasure : referenceMeasure ≠ 0) (hc : 0 < c)
include hreferenceMeasure hc

theorem prepared_curvature_closed_integrable {m : ℝ} (hm : 0 < m) (k : ℕ) :
    IntegrableOn (maxwellCurvatureCoefficient m k) (Ioi 0) D.radiusLaw := by
  letI := D.radiusLaw_probability hreferenceMeasure
  exact maxwell_curvature_coefficient_depth_integrable hm k D.radiusLaw
    (D.radiusLaw_inverse_nat_finite hreferenceMeasure hc (3 * k))

theorem prepared_curvature_closed_cutoff_limit {m : ℝ} (hm : 0 < m) (k : ℕ) :
    Tendsto (fun s : Finset MaxwellMomentum => ∫ L in Ioi (0 : ℝ),
      maxwellCurvatureCutoffCoefficient m k s L ∂D.radiusLaw) atTop
      (𝓝 (∫ L in Ioi (0 : ℝ), maxwellCurvatureCoefficient m k L ∂D.radiusLaw)) := by
  letI := D.radiusLaw_probability hreferenceMeasure
  exact maxwell_curvature_coefficient_cutoff_depth_tendsto hm k D.radiusLaw
    (D.radiusLaw_inverse_nat_finite hreferenceMeasure hc (3 * k))

theorem prepared_curvature_closed_joint_integral {m : ℝ} (hm : 0 < m) (k : ℕ) :
    Integrable (fun p : Ω × ℝ => maxwellCurvatureCoefficient m k p.2) D.jointLaw ∧
      (∫ L in Ioi (0 : ℝ), maxwellCurvatureCoefficient m k L ∂D.radiusLaw) =
        ∫ p, maxwellCurvatureCoefficient m k p.2 ∂D.jointLaw :=
  D.radius_source_integral_eq_joint _ (D.prepared_curvature_closed_integrable hreferenceMeasure hc hm k)

variable {r β : Type*} [Fintype r] [DecidableEq r] [Fintype β] [DecidableEq β]

omit [DecidableEq β] in
/-- Each actual closed/open/photon term of the finite-order source is
absolutely summable under the same charged-geometry preparation. -/
theorem prepared_curvature_source_graph_absolute {m : ℝ} (hm : 0 < m)
    (left right : r → MaxwellMomentum × Fin 4) {k : ℕ}
    (d : MaxwellOpenGraphIndex r β k) (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    (∫⁻ L in Ioi (0 : ℝ), ∑' q,
      ENNReal.ofReal ‖maxwellExternalOpenIndexedAmplitude m L left right d ep em q‖
        ∂D.radiusLaw) < ⊤ := by
  letI := D.radiusLaw_probability hreferenceMeasure
  exact maxwell_open_indexed_graph_order_shared_depth hm left right d ep em D.radiusLaw
    (D.radiusLaw_inverse_nat_finite hreferenceMeasure hc (3 * k))

omit [DecidableEq β] in
theorem prepared_curvature_source_graph_integrable {m : ℝ} (hm : 0 < m)
    (left right : r → MaxwellMomentum × Fin 4) {k : ℕ}
    (d : MaxwellOpenGraphIndex r β k) (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    IntegrableOn (fun L => ∑' q,
      maxwellExternalOpenIndexedAmplitude m L left right d ep em q) (Ioi 0) D.radiusLaw := by
  letI := D.radiusLaw_probability hreferenceMeasure
  exact maxwell_open_indexed_graph_depth_integrable hm left right d ep em D.radiusLaw
    (D.radiusLaw_inverse_nat_finite hreferenceMeasure hc (3 * maxwellOpenLayoutInternalCount d.1))

/-- This is the expansion of the literal prepared source coefficient,
with integrability established separately for every graph before the
finite sum is moved across the single depth integral. -/
theorem prepared_curvature_source_graph_expansion {m : ℝ} (hm : 0 < m)
    (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    (∫ L in Ioi (0 : ℝ),
      maxwellCurvatureOpenPhotonCoefficient m left right k ep em L ∂D.radiusLaw) =
      ∑ d ∈ (by classical exact (Finset.univ : Finset (MaxwellOpenGraphIndex r β k))), ∫ L in Ioi (0 : ℝ), ∑' q,
        maxwellExternalOpenIndexedAmplitude m L left right d ep em q ∂D.radiusLaw := by
  classical
  calc
    _ = ∫ L in Ioi (0 : ℝ), maxwellExternalOpenCoefficient m L left right k ep em
        ∂D.radiusLaw := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
      exact maxwell_curvature_open_photon_coefficient_eq hm hL left right k ep em
    _ = _ := by
      unfold maxwellExternalOpenCoefficient
      exact integral_finset_sum _ fun d _ =>
        D.prepared_curvature_source_graph_integrable hreferenceMeasure hc hm left right d ep em

theorem prepared_curvature_open_cutoff_integrable {m : ℝ} (hm : 0 < m)
    (s : Finset MaxwellMomentum) (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    IntegrableOn (maxwellCurvatureFixedOpenPhotonCoefficient m s left right k ep em)
      (Ioi 0) D.radiusLaw := by
  letI := D.radiusLaw_probability hreferenceMeasure
  exact maxwell_curvature_fixed_open_photon_coefficient_depth_integrable
    hm s left right k ep em D.radiusLaw (D.radiusLaw_inverse_nat_finite hreferenceMeasure hc (3 * k))

theorem prepared_curvature_open_integrable {m : ℝ} (hm : 0 < m)
    (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    IntegrableOn (maxwellCurvatureOpenPhotonCoefficient m left right k ep em)
      (Ioi 0) D.radiusLaw := by
  letI := D.radiusLaw_probability hreferenceMeasure
  exact maxwell_curvature_open_photon_coefficient_depth_integrable
    hm left right k ep em D.radiusLaw (D.radiusLaw_inverse_nat_finite hreferenceMeasure hc (3 * k))

theorem prepared_curvature_open_cutoff_limit {m : ℝ} (hm : 0 < m)
    (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    Tendsto (fun s : Finset MaxwellMomentum => ∫ L in Ioi (0 : ℝ),
      maxwellCurvatureFixedOpenPhotonCoefficient m s left right k ep em L ∂D.radiusLaw)
      atTop (𝓝 (∫ L in Ioi (0 : ℝ),
        maxwellCurvatureOpenPhotonCoefficient m left right k ep em L ∂D.radiusLaw)) := by
  letI := D.radiusLaw_probability hreferenceMeasure
  exact maxwell_curvature_open_photon_coefficient_depth_tendsto
    hm left right k ep em D.radiusLaw (D.radiusLaw_inverse_nat_finite hreferenceMeasure hc (3 * k))

theorem prepared_curvature_open_joint_integral {m : ℝ} (hm : 0 < m)
    (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    Integrable (fun p : Ω × ℝ =>
      maxwellCurvatureOpenPhotonCoefficient m left right k ep em p.2) D.jointLaw ∧
    (∫ L in Ioi (0 : ℝ), maxwellCurvatureOpenPhotonCoefficient m left right k ep em L ∂D.radiusLaw) =
      ∫ p, maxwellCurvatureOpenPhotonCoefficient m left right k ep em p.2 ∂D.jointLaw :=
  D.radius_source_integral_eq_joint _
    (D.prepared_curvature_open_integrable hreferenceMeasure hc hm left right k ep em)

/-- The cutoff is removed after the single original joint preparation.
No radius-dependent renormalization or new independently sampled radius
is introduced for any source component. -/
theorem prepared_curvature_open_joint_cutoff_limit {m : ℝ} (hm : 0 < m)
    (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    Tendsto (fun s : Finset MaxwellMomentum => ∫ p,
      maxwellCurvatureFixedOpenPhotonCoefficient m s left right k ep em p.2 ∂D.jointLaw)
      atTop (𝓝 (∫ p,
        maxwellCurvatureOpenPhotonCoefficient m left right k ep em p.2 ∂D.jointLaw)) := by
  have h := D.prepared_curvature_open_cutoff_limit hreferenceMeasure hc hm left right k ep em
  have hfinite (s : Finset MaxwellMomentum) :=
    (D.radius_source_integral_eq_joint _
      (D.prepared_curvature_open_cutoff_integrable hreferenceMeasure hc hm s left right k ep em)).2
  have hfull := (D.prepared_curvature_open_joint_integral hreferenceMeasure hc hm left right k ep em).2
  simpa only [hfinite, hfull] using h

end UV.WeightedRadialSource.MeasurableGroundFamily

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Prepared actual curvature source audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadialSource.MeasurableGroundFamily.radiusLaw_restrict_positive,
    `UV.WeightedRadialSource.MeasurableGroundFamily.radius_source_integral_eq_joint,
    `UV.WeightedRadialSource.MeasurableGroundFamily.prepared_curvature_closed_integrable,
    `UV.WeightedRadialSource.MeasurableGroundFamily.prepared_curvature_closed_cutoff_limit,
    `UV.WeightedRadialSource.MeasurableGroundFamily.prepared_curvature_closed_joint_integral,
    `UV.WeightedRadialSource.MeasurableGroundFamily.prepared_curvature_source_graph_absolute,
    `UV.WeightedRadialSource.MeasurableGroundFamily.prepared_curvature_source_graph_integrable,
    `UV.WeightedRadialSource.MeasurableGroundFamily.prepared_curvature_source_graph_expansion,
    `UV.WeightedRadialSource.MeasurableGroundFamily.prepared_curvature_open_cutoff_integrable,
    `UV.WeightedRadialSource.MeasurableGroundFamily.prepared_curvature_open_integrable,
    `UV.WeightedRadialSource.MeasurableGroundFamily.prepared_curvature_open_cutoff_limit,
    `UV.WeightedRadialSource.MeasurableGroundFamily.prepared_curvature_open_joint_integral,
    `UV.WeightedRadialSource.MeasurableGroundFamily.prepared_curvature_open_joint_cutoff_limit]
  for name in roots do
    unless env.contains name do throwError "Missing prepared actual curvature source root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved prepared actual curvature source axiom {dependency}"
  Lean.logInfo m!"Prepared actual curvature source roots passed: {roots.size}"
  Lean.logInfo m!"Prepared actual curvature source namespace audit passed: {names.length}"
  Lean.logInfo m!"Prepared actual curvature source transitive axioms: {state.axioms.toList}"
