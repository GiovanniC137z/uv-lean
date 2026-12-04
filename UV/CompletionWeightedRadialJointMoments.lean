import UV.CompletionWeightedRadialJointMeasure
import Lean.Util.CollectAxioms

/-! All inverse-radius moments under the single normalized geometry/state
law. Fubini is invoked only after the polynomial action envelope proves
joint integrability. -/

noncomputable section
open MeasureTheory Set Real Filter
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology

namespace UV.WeightedRadialSource.MeasurableGroundFamily

variable {Ω : Type*} [MeasurableSpace Ω] {referenceMeasure : Measure Ω} {c : ℝ}
variable (P : MeasurableGroundFamily referenceMeasure c)

def rawJointMomentDensity (s : ℝ) (p : Ω × ℝ) : ℝ :=
  p.2 ^ (-s) * P.rawJointDensity p

theorem rawJointMomentDensity_measurable (s : ℝ) :
    AEMeasurable (P.rawJointMomentDensity s) (referenceMeasure.prod radialMeasure) :=
  ((measurable_snd.pow_const (-s)).aemeasurable.mul P.rawJointDensity_measurable)

theorem rawJointMomentDensity_nonnegative [IsFiniteMeasure referenceMeasure] (s : ℝ) :
    0 ≤ᵐ[referenceMeasure.prod radialMeasure] P.rawJointMomentDensity s := by
  have hr : ∀ᵐ p : Ω × ℝ ∂referenceMeasure.prod radialMeasure, p.2 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [P.rawJointDensity_nonnegative, hr] with p hp hr
  exact mul_nonneg (Real.rpow_nonneg hr.1.le _) hp

theorem rawJointMomentDensity_row_eq (s : ℝ) (θ : Ω) (r : ℝ) :
    P.rawJointMomentDensity s (θ, r) = Real.exp (-P.profileAction θ) *
      inverseMomentDensity (P.profile θ) (P.ground θ).state s r := by
  unfold rawJointMomentDensity rawJointDensity radialDensity inverseMomentDensity
  ring

theorem rawJointMomentDensity_row_integrable (hc : 0 < c) (s : ℝ) (hs : 0 ≤ s) (θ : Ω) :
    Integrable (fun r => P.rawJointMomentDensity s (θ, r)) radialMeasure := by
  have hI := (source_inverse_moment_polynomial (P.admissible θ) hc (P.ground θ) s hs).2.1
  simpa only [P.rawJointMomentDensity_row_eq] using hI.const_mul (Real.exp (-P.profileAction θ))

theorem rawJointMomentDensity_row_integral (s : ℝ) (θ : Ω) :
    (∫ r, P.rawJointMomentDensity s (θ, r) ∂radialMeasure) =
      Real.exp (-P.profileAction θ) * inverseMoment (P.profile θ) (P.ground θ).state s := by
  simp only [P.rawJointMomentDensity_row_eq, integral_const_mul, inverseMoment]

theorem rawJointMomentDensity_row_norm_integral (s : ℝ) (θ : Ω) :
    (∫ r, ‖P.rawJointMomentDensity s (θ, r)‖ ∂radialMeasure) =
      Real.exp (-P.profileAction θ) * inverseMoment (P.profile θ) (P.ground θ).state s := by
  calc
    _ = ∫ r, P.rawJointMomentDensity s (θ, r) ∂radialMeasure := by
      apply integral_congr_ae
      filter_upwards [inverseMomentDensity_nonnegative (P.admissible θ) (P.ground θ) s] with r hr
      rw [P.rawJointMomentDensity_row_eq]
      exact Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hr)
    _ = _ := P.rawJointMomentDensity_row_integral s θ

theorem rawJointMomentDensity_integrable [IsFiniteMeasure referenceMeasure]
    (hc : 0 < c) (s : ℝ) (hs : 0 ≤ s) :
    Integrable (P.rawJointMomentDensity s) (referenceMeasure.prod radialMeasure) := by
  have hM := (P.rawJointMomentDensity_measurable s).aestronglyMeasurable
  apply (integrable_prod_iff hM).mpr
  refine ⟨Eventually.of_forall (P.rawJointMomentDensity_row_integrable hc s hs), ?_⟩
  let C := UV.RadialMomentPolynomial.coefficient c (inverseMomentOrder s)
  have hEnv := (UV.GibbsPolynomialEnvelope.action_polynomial_integrable referenceMeasure P.action_measurable
    (fun θ => (P.profileAction_positive θ).le) (4 * inverseMomentOrder s)).const_mul C
  apply hEnv.mono' hM.norm.integral_prod_right'
  exact Eventually.of_forall fun θ => by
    rw [P.rawJointMomentDensity_row_norm_integral]
    have hN := inverseMoment_nonnegative (P.admissible θ) (P.ground θ) s
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hN)]
    have hB := (source_inverse_moment_polynomial (P.admissible θ) hc (P.ground θ) s hs).2.2.2
    have h := mul_le_mul_of_nonneg_left hB (Real.exp_pos (-P.profileAction θ)).le
    convert h using 1; dsimp only [C, profileAction]; ring

theorem rawJointMomentDensity_integral [IsFiniteMeasure referenceMeasure]
    (hc : 0 < c) (s : ℝ) (hs : 0 ≤ s) :
    (∫ p, P.rawJointMomentDensity s p ∂referenceMeasure.prod radialMeasure) =
      ∫ θ, Real.exp (-P.profileAction θ) *
        inverseMoment (P.profile θ) (P.ground θ).state s ∂referenceMeasure := by
  rw [integral_prod _ (P.rawJointMomentDensity_integrable hc s hs)]
  simp only [P.rawJointMomentDensity_row_integral]

theorem joint_inverse_moment_integrable [IsFiniteMeasure referenceMeasure]
    (hreferenceMeasure : referenceMeasure ≠ 0) (hc : 0 < c) (s : ℝ) (hs : 0 ≤ s) :
    Integrable (fun p : Ω × ℝ => p.2 ^ (-s)) P.jointLaw := by
  have hZ := P.normalization_positive hreferenceMeasure
  have hm := (P.rawJointDensity_measurable.div_const P.normalization).ennreal_ofReal
  apply (integrable_withDensity_iff_integrable_smul₀' hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  apply ((P.rawJointMomentDensity_integrable hc s hs).div_const P.normalization).congr
  filter_upwards [P.rawJointDensity_nonnegative] with p hp
  rw [ENNReal.toReal_ofReal (div_nonneg hp hZ.le), smul_eq_mul]
  unfold rawJointMomentDensity
  ring

theorem joint_inverse_moment_formula [IsFiniteMeasure referenceMeasure]
    (hreferenceMeasure : referenceMeasure ≠ 0) (hc : 0 < c) (s : ℝ) (hs : 0 ≤ s) :
    (∫ p : Ω × ℝ, p.2 ^ (-s) ∂P.jointLaw) =
      P.normalization⁻¹ * (∫ θ, Real.exp (-P.profileAction θ) *
        inverseMoment (P.profile θ) (P.ground θ).state s ∂referenceMeasure) := by
  have hZ := P.normalization_positive hreferenceMeasure
  have hm := (P.rawJointDensity_measurable.div_const P.normalization).ennreal_ofReal
  rw [jointLaw, integral_withDensity_eq_integral_toReal_smul₀ hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ p, P.rawJointMomentDensity s p / P.normalization ∂referenceMeasure.prod radialMeasure := by
      apply integral_congr_ae
      filter_upwards [P.rawJointDensity_nonnegative] with p hp
      rw [ENNReal.toReal_ofReal (div_nonneg hp hZ.le), smul_eq_mul]
      unfold rawJointMomentDensity
      ring
    _ = _ := by
      rw [integral_div, P.rawJointMomentDensity_integral hc s hs]
      ring

end UV.WeightedRadialSource.MeasurableGroundFamily

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted joint moments audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadialSource.MeasurableGroundFamily.rawJointMomentDensity_measurable,
    `UV.WeightedRadialSource.MeasurableGroundFamily.rawJointMomentDensity_nonnegative,
    `UV.WeightedRadialSource.MeasurableGroundFamily.rawJointMomentDensity_row_eq,
    `UV.WeightedRadialSource.MeasurableGroundFamily.rawJointMomentDensity_row_integrable,
    `UV.WeightedRadialSource.MeasurableGroundFamily.rawJointMomentDensity_row_integral,
    `UV.WeightedRadialSource.MeasurableGroundFamily.rawJointMomentDensity_row_norm_integral,
    `UV.WeightedRadialSource.MeasurableGroundFamily.rawJointMomentDensity_integrable,
    `UV.WeightedRadialSource.MeasurableGroundFamily.rawJointMomentDensity_integral,
    `UV.WeightedRadialSource.MeasurableGroundFamily.joint_inverse_moment_integrable,
    `UV.WeightedRadialSource.MeasurableGroundFamily.joint_inverse_moment_formula]
  for name in roots do
    unless env.contains name do throwError "Missing weighted joint moments root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.WeightedRadialSource).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionWeightedRadialJointMoments"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted joint moments axiom {dependency}"
  Lean.logInfo m!"Weighted joint moments roots passed: {roots.size}"
  Lean.logInfo m!"Weighted joint moments namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted joint moments transitive axioms: {state.axioms.toList}"
