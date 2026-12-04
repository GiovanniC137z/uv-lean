import UV.CompletionWeightedRadialJointMoments
import Lean.Util.CollectAxioms

/-! The radius marginal of the one joint geometry/state law.  The
finite inverse moments supplied to graph estimates below are consequences
of the actual charged state, rather than assumptions on a new measure. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology ENNReal

namespace UV.WeightedRadialSource.MeasurableGroundFamily

variable {Ω : Type*} [MeasurableSpace Ω] {referenceMeasure : Measure Ω} {c : ℝ}
variable (P : MeasurableGroundFamily referenceMeasure c)

def radiusLaw : Measure ℝ := Measure.map Prod.snd P.jointLaw

theorem radiusLaw_probability [IsFiniteMeasure referenceMeasure] (hreferenceMeasure : referenceMeasure ≠ 0) :
    IsProbabilityMeasure P.radiusLaw := by
  letI := P.jointLaw_probability hreferenceMeasure
  exact Measure.isProbabilityMeasure_map measurable_snd.aemeasurable

theorem radiusLaw_mem [IsFiniteMeasure referenceMeasure] :
    ∀ᵐ r ∂P.radiusLaw, r ∈ Ioc (0 : ℝ) 1 :=
  (ae_map_iff measurable_snd.aemeasurable measurableSet_Ioc).mpr P.jointLaw_radius_mem

theorem radiusLaw_inverse_integrable [IsFiniteMeasure referenceMeasure]
    (hreferenceMeasure : referenceMeasure ≠ 0) (hc : 0 < c) (s : ℝ) (hs : 0 ≤ s) :
    Integrable (fun r : ℝ => r ^ (-s)) P.radiusLaw := by
  apply (integrable_map_measure (measurable_id.pow_const (-s)).aestronglyMeasurable
    measurable_snd.aemeasurable).mpr
  exact P.joint_inverse_moment_integrable hreferenceMeasure hc s hs

theorem radiusLaw_inverse_finite [IsFiniteMeasure referenceMeasure]
    (hreferenceMeasure : referenceMeasure ≠ 0) (hc : 0 < c) (s : ℝ) (hs : 0 ≤ s) :
    (∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal ((r⁻¹) ^ s) ∂P.radiusLaw) < ⊤ := by
  have hI : Integrable (fun r : ℝ => (r⁻¹) ^ s) P.radiusLaw := by
    simpa only [Real.rpow_neg_eq_inv_rpow] using P.radiusLaw_inverse_integrable hreferenceMeasure hc s hs
  have hN : 0 ≤ᵐ[P.radiusLaw] fun r : ℝ => (r⁻¹) ^ s := by
    filter_upwards [P.radiusLaw_mem] with r hr
    exact Real.rpow_nonneg (inv_nonneg.mpr hr.1.le) _
  have hFin := (hasFiniteIntegral_iff_ofReal hN).mp hI.2
  exact (setLIntegral_le_lintegral _ _).trans_lt hFin

theorem radiusLaw_inverse_nat_finite [IsFiniteMeasure referenceMeasure]
    (hreferenceMeasure : referenceMeasure ≠ 0) (hc : 0 < c) (n : ℕ) :
    (∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal ((r⁻¹) ^ n) ∂P.radiusLaw) < ⊤ := by
  simpa only [Real.rpow_natCast] using
    P.radiusLaw_inverse_finite hreferenceMeasure hc (n : ℝ) (Nat.cast_nonneg n)

theorem radiusLaw_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) (hF : StronglyMeasurable F) :
    (∫ r, F r ∂P.radiusLaw) = ∫ p, F p.2 ∂P.jointLaw :=
  integral_map_of_stronglyMeasurable measurable_snd hF

end UV.WeightedRadialSource.MeasurableGroundFamily

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Prepared radius law audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadialSource.MeasurableGroundFamily.radiusLaw_probability,
    `UV.WeightedRadialSource.MeasurableGroundFamily.radiusLaw_mem,
    `UV.WeightedRadialSource.MeasurableGroundFamily.radiusLaw_inverse_integrable,
    `UV.WeightedRadialSource.MeasurableGroundFamily.radiusLaw_inverse_finite,
    `UV.WeightedRadialSource.MeasurableGroundFamily.radiusLaw_inverse_nat_finite,
    `UV.WeightedRadialSource.MeasurableGroundFamily.radiusLaw_integral]
  for name in roots do
    unless env.contains name do throwError "Missing prepared radius law root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.WeightedRadialSource).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionWeightedRadialRadiusLaw"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved prepared radius law axiom {dependency}"
  Lean.logInfo m!"Prepared radius law roots passed: {roots.size}"
  Lean.logInfo m!"Prepared radius law namespace audit passed: {names.length}"
  Lean.logInfo m!"Prepared radius law transitive axioms: {state.axioms.toList}"
