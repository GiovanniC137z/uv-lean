import UV.CompletionChargedReturnJoint
import Lean.Util.CollectAxioms

/-! Positive finite return normalization and all inverse-duration moments
from the inverse-radius moments of one preparation.  The conclusions
refer to the literal joint measure and its actual duration marginal. -/

noncomputable section
open Set MeasureTheory Real
open scoped ENNReal

namespace UV.ChargedReturn

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {radius : Ω → ℝ}

theorem logarithmic_cost_le_inverse {r : ℝ} (hr : 0 < r) :
    -log r ≤ r⁻¹ := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at h
  linarith

theorem joint_logarithmic_cost_finite
    (hmem : ∀ᵐ ω ∂μ, radius ω ∈ Ioc (0 : ℝ) 1)
    (hInv : (∫⁻ ω, ENNReal.ofReal ((radius ω) ^ (-(1 : ℝ))) ∂μ) < ⊤) :
    (∫⁻ ω, ENNReal.ofReal (-log (radius ω)) ∂μ) < ⊤ := by
  apply lt_of_le_of_lt (b := ∫⁻ ω, ENNReal.ofReal ((radius ω) ^ (-(1 : ℝ))) ∂μ)
  · apply lintegral_mono_ae
    filter_upwards [hmem] with ω hω
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.rpow_neg_one] using logarithmic_cost_le_inverse hω.1
  · exact hInv

theorem mapped_short_return_finite (hr : Measurable radius)
    (hmem : ∀ᵐ ω ∂μ, radius ω ∈ Ioc (0 : ℝ) 1)
    (hInv : ∀ s : ℝ, 0 < s →
      (∫⁻ ω, ENNReal.ofReal ((radius ω) ^ (-s)) ∂μ) < ⊤)
    (p : ℝ) (hp : 0 < p) :
    (∫⁻ r, ChargedBridge.shortReturn p r ∂Measure.map radius μ) < ⊤ := by
  have hm : ∀ᵐ r ∂Measure.map radius μ, r ∈ Ioc (0 : ℝ) 1 :=
    (ae_map_iff hr.aemeasurable measurableSet_Ioc).mpr hmem
  apply (ChargedBridge.shared_midpoint_iff (Measure.map radius μ) hm hp).mpr
  rw [lintegral_map (by fun_prop) hr]
  simpa only [neg_mul] using hInv (2 * p) (by positivity)

theorem jointMeasure_partition [IsProbabilityMeasure μ]
    (hr : Measurable radius)
    (hmem : ∀ᵐ ω ∂μ, radius ω ∈ Ioc (0 : ℝ) 1)
    (hInv : ∀ s : ℝ, 0 < s →
      (∫⁻ ω, ENNReal.ofReal ((radius ω) ^ (-s)) ∂μ) < ⊤) :
    0 < jointMeasure μ radius univ ∧ jointMeasure μ radius univ < ⊤ := by
  letI : IsProbabilityMeasure (Measure.map radius μ) :=
    Measure.isProbabilityMeasure_map hr.aemeasurable
  constructor
  · rw [jointMeasure_mass μ hr]
    exact ChargedBridge.duration_positive _
  · exact (jointMeasure_normalization_iff μ hr hmem).mpr
      (joint_logarithmic_cost_finite μ hmem (hInv 1 zero_lt_one))

/-- One normalized duration marginal simultaneously has all inverse
moments and every finite-order Wilson visit budget. -/
theorem normalized_duration_all_moments [IsProbabilityMeasure μ]
    (hr : Measurable radius)
    (hmem : ∀ᵐ ω ∂μ, radius ω ∈ Ioc (0 : ℝ) 1)
    (hInv : ∀ s : ℝ, 0 < s →
      (∫⁻ ω, ENNReal.ofReal ((radius ω) ^ (-s)) ∂μ) < ⊤) :
    let ρ := ChargedBridge.normalizedDuration (Measure.map radius μ)
    IsProbabilityMeasure ρ ∧ ρ {0} = 0 ∧
      (∀ p : ℝ, 0 < p →
        (∫⁻ L in Ioi (0 : ℝ), ENNReal.ofReal (L ^ (-p)) ∂ρ) < ⊤) ∧
      ∀ n : ℕ, (∫⁻ L in Ici (0 : ℝ), (wilsonVisitBudget L) ^ n ∂ρ) < ⊤ := by
  letI : IsProbabilityMeasure (Measure.map radius μ) :=
    Measure.isProbabilityMeasure_map hr.aemeasurable
  exact ChargedBridge.midpoint_normalized_wilson _
    (mapped_short_return_finite μ hr hmem hInv)

theorem normalizedJoint_probability [IsProbabilityMeasure μ]
    (hr : Measurable radius)
    (hmem : ∀ᵐ ω ∂μ, radius ω ∈ Ioc (0 : ℝ) 1)
    (hInv : ∀ s : ℝ, 0 < s →
      (∫⁻ ω, ENNReal.ofReal ((radius ω) ^ (-s)) ∂μ) < ⊤) :
    IsProbabilityMeasure (normalizedJoint μ radius) := by
  obtain ⟨hp, hf⟩ := jointMeasure_partition μ hr hmem hInv
  constructor
  change (jointMeasure μ radius univ)⁻¹ * jointMeasure μ radius univ = 1
  exact ENNReal.inv_mul_cancel hp.ne' hf.ne

theorem normalized_duration_positive_ae [SFinite μ] (hr : Measurable radius) :
    ∀ᵐ L ∂ChargedBridge.normalizedDuration (Measure.map radius μ), 0 < L := by
  rw [← normalizedJoint_duration_marginal μ hr]
  exact (ae_map_iff measurable_snd.aemeasurable measurableSet_Ioi).mpr
    (normalizedJoint_duration_positive_ae μ)

/-- The inverse moment is finite on the complete joint preparation,
before forgetting its metric/radius coordinate. -/
theorem normalizedJoint_inverse_moment [IsProbabilityMeasure μ]
    (hr : Measurable radius)
    (hmem : ∀ᵐ ω ∂μ, radius ω ∈ Ioc (0 : ℝ) 1)
    (hInv : ∀ s : ℝ, 0 < s →
      (∫⁻ ω, ENNReal.ofReal ((radius ω) ^ (-s)) ∂μ) < ⊤)
    {p : ℝ} (hp : 0 < p) :
    (∫⁻ z, ENNReal.ofReal (z.2 ^ (-p)) ∂normalizedJoint μ radius) < ⊤ := by
  have h := (normalized_duration_all_moments μ hr hmem hInv).2.2.1 p hp
  rw [Measure.restrict_eq_self_of_ae_mem (s := Ioi (0 : ℝ)) (normalized_duration_positive_ae μ hr)] at h
  rw [← normalizedJoint_duration_marginal μ hr,
    lintegral_map (by fun_prop) measurable_snd] at h
  exact h

end UV.ChargedReturn

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Joint return moment audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ChargedReturn.logarithmic_cost_le_inverse,
    `UV.ChargedReturn.joint_logarithmic_cost_finite,
    `UV.ChargedReturn.mapped_short_return_finite,
    `UV.ChargedReturn.jointMeasure_partition,
    `UV.ChargedReturn.normalized_duration_all_moments,
    `UV.ChargedReturn.normalizedJoint_probability,
    `UV.ChargedReturn.normalized_duration_positive_ae,
    `UV.ChargedReturn.normalizedJoint_inverse_moment]
  for name in roots do
    unless env.contains name do throwError "Missing joint return moment root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.ChargedReturn).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionChargedReturnMoments"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved joint return moment axiom {dependency}"
  Lean.logInfo m!"Joint return moment roots passed: {roots.size}"
  Lean.logInfo m!"Joint return moment namespace audit passed: {names.length}"
  Lean.logInfo m!"Joint return moment transitive axioms: {state.axioms.toList}"
