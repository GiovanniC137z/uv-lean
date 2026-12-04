import UV.CompletionWeightedRadialMomentBounds
import UV.CompletionGibbsPolynomialEnvelope
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Lean.Util.CollectAxioms

/-! One actual joint geometry/radius probability measure.

The source explicitly assumes measurability of its chosen states and
kernel assignments.  The family below records precisely the finite-action
profiles, their already constructed ground states, and the measurability
needed for the joint integral. The normalization is derived, not assumed.
-/

noncomputable section
open MeasureTheory Set Real Filter
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open scoped Topology

namespace UV.WeightedRadialSource

structure MeasurableGroundFamily {Ω : Type*} [MeasurableSpace Ω]
    (referenceMeasure : Measure Ω) (c : ℝ) where
  profile : Ω → ℝ → ℝ
  slope : Ω → ℝ → ℝ
  admissible : ∀ θ, SourceFiniteCurvatureProfile (profile θ) (slope θ)
  ground : ∀ θ, RadialGroundState (profile θ) c
  action_measurable : Measurable (fun θ => action (profile θ) (slope θ))
  density_measurable : AEMeasurable
    (fun p : Ω × ℝ => profile p.1 p.2 * ((ground p.1).state p.2) ^ 2)
    (referenceMeasure.prod radialMeasure)

namespace MeasurableGroundFamily

variable {Ω : Type*} [MeasurableSpace Ω] {referenceMeasure : Measure Ω} {c : ℝ}
variable (P : MeasurableGroundFamily referenceMeasure c)

def radialDensity (p : Ω × ℝ) : ℝ :=
  P.profile p.1 p.2 * ((P.ground p.1).state p.2) ^ 2

def profileAction (θ : Ω) : ℝ := action (P.profile θ) (P.slope θ)

def rawJointDensity (p : Ω × ℝ) : ℝ :=
  Real.exp (-P.profileAction p.1) * P.radialDensity p

def normalization : ℝ := UV.GibbsPolynomialEnvelope.actionNormalization referenceMeasure P.profileAction

def jointLaw : Measure (Ω × ℝ) :=
  (referenceMeasure.prod radialMeasure).withDensity (fun p => ENNReal.ofReal (P.rawJointDensity p / P.normalization))

theorem profileAction_positive (θ : Ω) : 0 < P.profileAction θ :=
  action_positive (P.admissible θ)

theorem radialDensity_row_integrable (θ : Ω) :
    Integrable (fun r => P.radialDensity (θ, r)) radialMeasure :=
  ((P.admissible θ).profile_continuous.mul ((P.ground θ).state_continuous.pow 2).continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem radialDensity_row_normalized (θ : Ω) :
    (∫ r, P.radialDensity (θ, r) ∂radialMeasure) = 1 :=
  (P.ground θ).normalized

theorem radialDensity_row_nonnegative (θ : Ω) :
    0 ≤ᵐ[radialMeasure] fun r => P.radialDensity (θ, r) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact mul_nonneg ((UV.WeightedRadialCurvatureSource.source_profile_positive (P.admissible θ)) hr).le (sq_nonneg _)

theorem rawJointDensity_measurable : AEMeasurable P.rawJointDensity (referenceMeasure.prod radialMeasure) :=
  (((P.action_measurable.neg.exp).comp measurable_fst).aemeasurable.mul P.density_measurable)

theorem rawJointDensity_nonnegative [IsFiniteMeasure referenceMeasure] :
    0 ≤ᵐ[referenceMeasure.prod radialMeasure] P.rawJointDensity := by
  have hr : ∀ᵐ p : Ω × ℝ ∂referenceMeasure.prod radialMeasure, p.2 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hr] with p hp
  exact mul_nonneg (Real.exp_pos _).le
    (mul_nonneg ((UV.WeightedRadialCurvatureSource.source_profile_positive (P.admissible p.1)) hp).le (sq_nonneg _))

theorem rawJointDensity_row_integrable (θ : Ω) :
    Integrable (fun r => P.rawJointDensity (θ, r)) radialMeasure :=
  (P.radialDensity_row_integrable θ).const_mul (Real.exp (-P.profileAction θ))

theorem rawJointDensity_row_integral (θ : Ω) :
    (∫ r, P.rawJointDensity (θ, r) ∂radialMeasure) = Real.exp (-P.profileAction θ) := by
  simp only [rawJointDensity, integral_const_mul, P.radialDensity_row_normalized, mul_one]

theorem rawJointDensity_row_norm_integral (θ : Ω) :
    (∫ r, ‖P.rawJointDensity (θ, r)‖ ∂radialMeasure) = Real.exp (-P.profileAction θ) := by
  calc
    _ = ∫ r, P.rawJointDensity (θ, r) ∂radialMeasure := by
      apply integral_congr_ae
      filter_upwards [P.radialDensity_row_nonnegative θ] with r hr
      exact Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hr)
    _ = _ := P.rawJointDensity_row_integral θ

theorem rawJointDensity_integrable [IsFiniteMeasure referenceMeasure] :
    Integrable P.rawJointDensity (referenceMeasure.prod radialMeasure) := by
  apply (integrable_prod_iff P.rawJointDensity_measurable.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall P.rawJointDensity_row_integrable, ?_⟩
  simpa only [P.rawJointDensity_row_norm_integral] using
    UV.GibbsPolynomialEnvelope.action_weight_integrable referenceMeasure P.action_measurable
      (fun θ => (P.profileAction_positive θ).le)

theorem rawJointDensity_integral [IsFiniteMeasure referenceMeasure] :
    (∫ p, P.rawJointDensity p ∂referenceMeasure.prod radialMeasure) = P.normalization := by
  rw [integral_prod _ P.rawJointDensity_integrable]
  simp only [P.rawJointDensity_row_integral, normalization,
    UV.GibbsPolynomialEnvelope.actionNormalization]

theorem normalization_positive [IsFiniteMeasure referenceMeasure] (hreferenceMeasure : referenceMeasure ≠ 0) : 0 < P.normalization :=
  UV.GibbsPolynomialEnvelope.actionNormalization_positive referenceMeasure hreferenceMeasure P.action_measurable
    (fun θ => (P.profileAction_positive θ).le)

theorem jointLaw_probability [IsFiniteMeasure referenceMeasure] (hreferenceMeasure : referenceMeasure ≠ 0) :
    IsProbabilityMeasure P.jointLaw := by
  have hZ := P.normalization_positive hreferenceMeasure
  have hN : 0 ≤ᵐ[referenceMeasure.prod radialMeasure] fun p => P.rawJointDensity p / P.normalization :=
    P.rawJointDensity_nonnegative.mono fun _ h => div_nonneg h hZ.le
  constructor
  rw [jointLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (P.rawJointDensity_integrable.div_const _) hN,
    integral_div, P.rawJointDensity_integral, div_self hZ.ne', ENNReal.ofReal_one]

theorem jointLaw_radius_mem [IsFiniteMeasure referenceMeasure] :
    ∀ᵐ p ∂P.jointLaw, p.2 ∈ Ioc (0 : ℝ) 1 := by
  apply (withDensity_absolutelyContinuous (referenceMeasure.prod radialMeasure) _).ae_le
  exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)

end MeasurableGroundFamily
end UV.WeightedRadialSource

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted joint preparation audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadialSource.MeasurableGroundFamily.profileAction_positive,
    `UV.WeightedRadialSource.MeasurableGroundFamily.radialDensity_row_integrable,
    `UV.WeightedRadialSource.MeasurableGroundFamily.radialDensity_row_normalized,
    `UV.WeightedRadialSource.MeasurableGroundFamily.radialDensity_row_nonnegative,
    `UV.WeightedRadialSource.MeasurableGroundFamily.rawJointDensity_measurable,
    `UV.WeightedRadialSource.MeasurableGroundFamily.rawJointDensity_nonnegative,
    `UV.WeightedRadialSource.MeasurableGroundFamily.rawJointDensity_row_integrable,
    `UV.WeightedRadialSource.MeasurableGroundFamily.rawJointDensity_row_integral,
    `UV.WeightedRadialSource.MeasurableGroundFamily.rawJointDensity_row_norm_integral,
    `UV.WeightedRadialSource.MeasurableGroundFamily.rawJointDensity_integrable,
    `UV.WeightedRadialSource.MeasurableGroundFamily.rawJointDensity_integral,
    `UV.WeightedRadialSource.MeasurableGroundFamily.normalization_positive,
    `UV.WeightedRadialSource.MeasurableGroundFamily.jointLaw_probability,
    `UV.WeightedRadialSource.MeasurableGroundFamily.jointLaw_radius_mem]
  for name in roots do
    unless env.contains name do throwError "Missing weighted joint preparation root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.WeightedRadialSource).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionWeightedRadialJointMeasure"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted joint preparation axiom {dependency}"
  Lean.logInfo m!"Weighted joint preparation roots passed: {roots.size}"
  Lean.logInfo m!"Weighted joint preparation namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted joint preparation transitive axioms: {state.axioms.toList}"
