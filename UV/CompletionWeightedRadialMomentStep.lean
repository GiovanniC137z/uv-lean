import UV.CompletionWeightedRadialMultiplier
import UV.CompletionNonnegativeFatou
import Lean.Util.CollectAxioms

/-! The weighted estimate before removal of the positive regularization.
The singular sixth moment is proved integrable from the actual multiplied
energy; it is never inserted as an input assumption. -/

noncomputable section
open MeasureTheory Set Real Filter
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.WeightedRadial
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open scoped Topology ContDiff

namespace UV.WeightedRadialSource

def inverseMomentDensity (f ψ : ℝ → ℝ) (t : ℝ) (r : ℝ) : ℝ :=
  r ^ (-t) * (f r * (ψ r) ^ 2)

def inverseMoment (f ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r, inverseMomentDensity f ψ t r ∂radialMeasure

theorem inverseMoment_zero {f : ℝ → ℝ} {c : ℝ} (S : RadialGroundState f c) :
    inverseMoment f S.state 0 = 1 := by
  simpa [inverseMoment, inverseMomentDensity] using S.normalized

theorem inverseMomentDensity_measurable {f g : ℝ → ℝ}
    (D : SourceFiniteCurvatureProfile f g) {c : ℝ} (S : RadialGroundState f c) (t : ℝ) :
    AEStronglyMeasurable (inverseMomentDensity f S.state t) radialMeasure := by
  exact ((measurable_id.pow_const (-t)).aemeasurable.mul
    ((source_profile_integrable D).aemeasurable.mul
      (S.state_continuous.measurable.aemeasurable.pow_const 2))).aestronglyMeasurable

theorem inverseMomentDensity_nonnegative {f g : ℝ → ℝ}
    (D : SourceFiniteCurvatureProfile f g) {c : ℝ} (S : RadialGroundState f c) (t : ℝ) :
    0 ≤ᵐ[radialMeasure] inverseMomentDensity f S.state t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact mul_nonneg (Real.rpow_nonneg hr.1.le _) (mul_nonneg
    ((UV.WeightedRadialCurvatureSource.source_profile_positive D) hr).le (sq_nonneg _))

theorem inverseMoment_nonnegative {f g : ℝ → ℝ}
    (D : SourceFiniteCurvatureProfile f g) {c : ℝ} (S : RadialGroundState f c) (t : ℝ) :
    0 ≤ inverseMoment f S.state t :=
  integral_nonneg_of_ae (inverseMomentDensity_nonnegative D S t)

theorem cubic_potential_control {A c y r : ℝ} (hA : 0 < A) (hy : 0 < y)
    (hr : 0 < r) (hbound : y ≤ A * r ^ 3) :
    (c / A) ^ 2 * (r ^ 6)⁻¹ * y ≤ c ^ 2 * y⁻¹ := by
  have hsq : y ^ 2 ≤ A ^ 2 * r ^ 6 := by
    convert pow_le_pow_left₀ hy.le hbound 2 using 1; ring
  have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg c)
  have hdiv : (c ^ 2 * y) / (A ^ 2 * r ^ 6) ≤ c ^ 2 / y := by
    apply (div_le_div_iff₀ (by positivity) hy).mpr
    nlinarith only [hmul]
  convert hdiv using 1; field_simp

theorem cubic_absorption {B t z : ℝ} (hB : 0 < B) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    t ^ 2 / 4 * z ≤ B ^ 2 / 2 * z ^ 3 + t ^ 3 / B := by
  by_cases hzt : B * z ≤ t
  · have h := mul_le_mul_of_nonneg_left hzt (sq_nonneg t)
    have hsmall : t ^ 2 / 4 * z ≤ t ^ 3 / B := by
      apply (le_div_iff₀ hB).mpr
      nlinarith [mul_nonneg (sq_nonneg t) hz]
    have hn : 0 ≤ B ^ 2 / 2 * z ^ 3 := by positivity
    linarith only [hsmall, hn]
  · have hsq := pow_le_pow_left₀ ht (le_of_lt (lt_of_not_ge hzt)) 2
    have hmul := mul_le_mul_of_nonneg_right hsq hz
    have hn : 0 ≤ t ^ 3 / B := by positivity
    have hn' : 0 ≤ B ^ 2 * z ^ 3 := by positivity
    nlinarith only [hmul, hn, hn']

theorem bounded_multiplier_inverse_six_bound {f g : ℝ → ℝ}
    (D : SourceFiniteCurvatureProfile f g) {c : ℝ} (hc : 0 < c)
    (S : RadialGroundState f c) {t : ℝ} (ht : 0 ≤ t)
    (hMt : Integrable (inverseMomentDensity f S.state t) radialMeasure)
    (W V : ℝ → ℝ) (hW : Continuous W) (hV : Continuous V)
    (hWD : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt W (V r) r)
    (hWbound : ∀ r ∈ Ioo (0 : ℝ) 1, W r ^ 2 ≤ r ^ (-t))
    (hVbound : ∀ r ∈ Ioo (0 : ℝ) 1,
      V r ^ 2 ≤ t ^ 2 / 4 * (r ^ 2)⁻¹ * W r ^ 2) :
    Integrable (fun r => (r ^ 6)⁻¹ * W r ^ 2 * (f r * S.state r ^ 2)) radialMeasure ∧
      (∫ r, (r ^ 6)⁻¹ * W r ^ 2 * (f r * S.state r ^ 2) ∂radialMeasure) ≤
        2 * (c / action f g)⁻¹ ^ 2 *
          (S.energy + t ^ 3 / (c / action f g)) * inverseMoment f S.state t := by
  let B := c / action f g
  let Q := weightedEnergyDensity f c (fun r => W r * S.state r)
  let M := fun r => W r ^ 2 * (f r * S.state r ^ 2)
  let H := fun r => (r ^ 6)⁻¹ * M r
  let R := fun r => f r * V r ^ 2 * S.state r ^ 2
  have hB : 0 < B := div_pos hc (action_positive D)
  have hmem : ∀ᵐ r ∂radialMeasure, r ∈ Ioo (0 : ℝ) 1 := by
    rw [UV.ContinueCollarHSIdentity.radial_measure_eq_open]
    exact ae_restrict_mem measurableSet_Ioo
  have hMI : Integrable M radialMeasure :=
    ((hW.pow 2).continuousOn.mul (D.profile_continuous.mul
      (S.state_continuous.pow 2).continuousOn)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hRI : Integrable R radialMeasure :=
    ((D.profile_continuous.mul (hV.pow 2).continuousOn).mul
      (S.state_continuous.pow 2).continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  obtain ⟨hQI, hidentity⟩ := weighted_ground_multiplier_identity D S W V hW hV hWD
  have hQM : (∫ r, Q r ∂radialMeasure) =
      S.energy * (∫ r, M r ∂radialMeasure) + ∫ r, R r ∂radialMeasure := by
    convert hidentity using 1
    congr 1
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun r => by dsimp [M]; ring
  have hHn (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : 0 ≤ H r := by
    have hfr := (D.profile_positive r hr).le
    dsimp [H, M]
    positivity
  have hpotential (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : B ^ 2 * H r ≤ Q r := by
    have h := mul_le_mul_of_nonneg_right
      (cubic_potential_control (c := c) (action_positive D) (D.profile_positive r hr) hr.1
        (by simpa only [profileExtension_eq f ⟨hr.1.le, hr.2.le⟩] using
          (extension_cubic_bound D) r ⟨hr.1, hr.2.le⟩))
      (sq_nonneg (W r * S.state r))
    have hkin : 0 ≤ f r * deriv (fun x => W x * S.state x) r ^ 2 := by
      exact mul_nonneg (D.profile_positive r hr).le (sq_nonneg _)
    dsimp [B, H, M, Q, weightedEnergyDensity]
    nlinarith only [h, hkin]
  have hHm : AEStronglyMeasurable H radialMeasure :=
    (((measurable_id.pow_const 6).aemeasurable.inv).mul hMI.aemeasurable).aestronglyMeasurable
  have hHI : Integrable H radialMeasure := by
    apply (hQI.const_mul (B ^ 2)⁻¹).mono' hHm
    filter_upwards [hmem] with r hr
    rw [Real.norm_of_nonneg (hHn r hr)]
    have h := (le_div_iff₀ (sq_pos_of_pos hB)).mpr (by
      nlinarith only [hpotential r hr] : H r * B ^ 2 ≤ Q r)
    simpa only [div_eq_mul_inv, mul_comm] using h
  have hAbs : ∀ᵐ r ∂radialMeasure,
      R r ≤ B ^ 2 / 2 * H r + t ^ 3 / B * M r := by
    filter_upwards [hmem] with r hr
    have hρ : 0 ≤ f r * S.state r ^ 2 :=
      mul_nonneg (D.profile_positive r hr).le (sq_nonneg _)
    have hfirst := mul_le_mul_of_nonneg_right (hVbound r hr) hρ
    have hM : 0 ≤ M r := mul_nonneg (sq_nonneg _) hρ
    have hsecond := mul_le_mul_of_nonneg_right
      (cubic_absorption hB ht (inv_nonneg.mpr (sq_nonneg r))) hM
    have hp : ((r ^ 2)⁻¹) ^ 3 = (r ^ 6)⁻¹ := by
      rw [inv_pow, ← pow_mul]
    rw [hp] at hsecond
    dsimp [R, M, H] at *
    nlinarith only [hfirst, hsecond]
  have hIntPot : B ^ 2 * (∫ r, H r ∂radialMeasure) ≤ ∫ r, Q r ∂radialMeasure := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hHI.const_mul _) hQI
    filter_upwards [hmem] with r hr using hpotential r hr
  have hIntErr : (∫ r, R r ∂radialMeasure) ≤
      B ^ 2 / 2 * (∫ r, H r ∂radialMeasure) + t ^ 3 / B * (∫ r, M r ∂radialMeasure) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hHI.const_mul _) (hMI.const_mul _)]
    exact integral_mono_ae hRI ((hHI.const_mul _).add (hMI.const_mul _)) hAbs
  have hMass : (∫ r, M r ∂radialMeasure) ≤ inverseMoment f S.state t := by
    apply integral_mono_ae hMI hMt
    filter_upwards [hmem] with r hr
    exact mul_le_mul_of_nonneg_right (hWbound r hr)
      (mul_nonneg (D.profile_positive r hr).le (sq_nonneg _))
  have hCoef : 0 ≤ S.energy + t ^ 3 / B :=
    add_nonneg S.energy_positive.le (div_nonneg (pow_nonneg ht _) hB.le)
  have hFinal : (∫ r, H r ∂radialMeasure) ≤
      2 * B⁻¹ ^ 2 * (S.energy + t ^ 3 / B) * inverseMoment f S.state t := by
    have hA : B ^ 2 * (∫ r, H r ∂radialMeasure) ≤
        2 * (S.energy + t ^ 3 / B) * inverseMoment f S.state t := by
      have hMass' := mul_le_mul_of_nonneg_left hMass hCoef
      nlinarith only [hIntPot, hIntErr, hQM, hMass']
    have hDiv := (le_div_iff₀ (sq_pos_of_pos hB)).mpr (by
      nlinarith only [hA] : (∫ r, H r ∂radialMeasure) * B ^ 2 ≤
        2 * (S.energy + t ^ 3 / B) * inverseMoment f S.state t)
    convert hDiv using 1; field_simp
  constructor
  · convert hHI using 1
    ext r
    dsimp [H, M]
    ring
  · convert hFinal using 1
    congr 1
    ext r
    dsimp [H, M]
    ring

end UV.WeightedRadialSource

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted moment step audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadialSource.inverseMoment_zero,
    `UV.WeightedRadialSource.inverseMomentDensity_measurable,
    `UV.WeightedRadialSource.inverseMomentDensity_nonnegative,
    `UV.WeightedRadialSource.inverseMoment_nonnegative,
    `UV.WeightedRadialSource.cubic_potential_control,
    `UV.WeightedRadialSource.cubic_absorption,
    `UV.WeightedRadialSource.bounded_multiplier_inverse_six_bound]
  for name in roots do
    unless env.contains name do throwError "Missing weighted moment step root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted moment step axiom {dependency}"
  Lean.logInfo m!"Weighted moment step roots passed: {roots.size}"
  Lean.logInfo m!"Weighted moment step namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted moment step transitive axioms: {state.axioms.toList}"
