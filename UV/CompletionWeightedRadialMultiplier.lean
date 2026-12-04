import UV.CompletionWeightedRadialPreparedState
import Lean.Util.CollectAxioms

/-! The actual weighted eigenfunction identity for bounded C1 multipliers.
The energy of the multiplied state is first proved integrable. The
identity then follows from the literal flux equation and its vanishing
endpoint product, without assuming a form-domain multiplication law.
-/

noncomputable section
open MeasureTheory Set Real Filter
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.WeightedRadial
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open scoped Topology ContDiff InnerProductSpace

namespace UV.WeightedRadialSource

theorem source_profile_integrable {f g : ℝ → ℝ} (D : SourceFiniteCurvatureProfile f g) :
    Integrable f radialMeasure :=
  D.profile_continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem energy_density_aestronglyMeasurable {f : ℝ → ℝ}
    (hf : AEMeasurable f radialMeasure) (c : ℝ) (ψ : ℝ → ℝ) (hψ : Measurable ψ) :
    AEStronglyMeasurable (weightedEnergyDensity f c ψ) radialMeasure := by
  exact ((hf.mul ((measurable_deriv ψ).aemeasurable.pow_const 2)).add
    ((aemeasurable_const.mul hf.inv).mul (hψ.aemeasurable.pow_const 2))).aestronglyMeasurable

theorem multiplied_energy_bound (f ψ W V : ℝ → ℝ) (c : ℝ) {r C : ℝ}
    (hf : 0 ≤ f r) (hW : |W r| ≤ C)
    (hD : deriv (fun x => W x * ψ x) r = V r * ψ r + W r * deriv ψ r) :
    weightedEnergyDensity f c (fun x => W x * ψ x) r ≤
      2 * C ^ 2 * weightedEnergyDensity f c ψ r + 2 * (f r * V r ^ 2 * ψ r ^ 2) := by
  have hW2 : (W r) ^ 2 ≤ C ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hW 2
  have hP : 0 ≤ c ^ 2 * (f r)⁻¹ * ψ r ^ 2 := by positivity
  have hG : f r * (W r * deriv ψ r) ^ 2 ≤ C ^ 2 * (f r * deriv ψ r ^ 2) := by
    have h := mul_le_mul_of_nonneg_right hW2 (mul_nonneg hf (sq_nonneg (deriv ψ r)))
    convert h using 1; ring
  have hV : c ^ 2 * (f r)⁻¹ * (W r * ψ r) ^ 2 ≤
      C ^ 2 * (c ^ 2 * (f r)⁻¹ * ψ r ^ 2) := by
    have h := mul_le_mul_of_nonneg_right hW2 hP
    convert h using 1; ring
  have hsq : (V r * ψ r + W r * deriv ψ r) ^ 2 ≤
      2 * (V r * ψ r) ^ 2 + 2 * (W r * deriv ψ r) ^ 2 := by
    nlinarith [sq_nonneg (V r * ψ r - W r * deriv ψ r)]
  calc
    _ = f r * (V r * ψ r + W r * deriv ψ r) ^ 2 +
        c ^ 2 * (f r)⁻¹ * (W r * ψ r) ^ 2 := by rw [weightedEnergyDensity, hD]
    _ ≤ f r * (2 * (V r * ψ r) ^ 2 + 2 * (W r * deriv ψ r) ^ 2) +
        C ^ 2 * (c ^ 2 * (f r)⁻¹ * ψ r ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hsq hf) hV
    _ = 2 * (f r * V r ^ 2 * ψ r ^ 2) +
        2 * (f r * (W r * deriv ψ r) ^ 2) + C ^ 2 * (c ^ 2 * (f r)⁻¹ * ψ r ^ 2) := by ring
    _ ≤ 2 * (f r * V r ^ 2 * ψ r ^ 2) +
        2 * (C ^ 2 * (f r * deriv ψ r ^ 2)) + C ^ 2 * (c ^ 2 * (f r)⁻¹ * ψ r ^ 2) := by
      linarith only [hG]
    _ ≤ 2 * (f r * V r ^ 2 * ψ r ^ 2) +
        2 * (C ^ 2 * (f r * deriv ψ r ^ 2)) + 2 * (C ^ 2 * (c ^ 2 * (f r)⁻¹ * ψ r ^ 2)) := by
      linarith [mul_nonneg (sq_nonneg C) hP]
    _ = _ := by unfold weightedEnergyDensity; ring

theorem weighted_ground_multiplier_identity {f g : ℝ → ℝ}
    (D : SourceFiniteCurvatureProfile f g) {c : ℝ} (S : RadialGroundState f c)
    (W V : ℝ → ℝ) (hW : Continuous W) (hV : Continuous V)
    (hWD : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt W (V r) r) :
    Integrable (weightedEnergyDensity f c (fun r => W r * S.state r)) radialMeasure ∧
      weightedEnergy f c (fun r => W r * S.state r) =
        S.energy * (∫ r, f r * (W r * S.state r) ^ 2 ∂radialMeasure) +
          ∫ r, f r * (V r) ^ 2 * (S.state r) ^ 2 ∂radialMeasure := by
  let ψ := S.state
  let η := S.flux
  let Q := weightedEnergyDensity f c (fun r => W r * ψ r)
  let mass := fun r => f r * (W r * ψ r) ^ 2
  let error := fun r => f r * V r ^ 2 * ψ r ^ 2
  have hCψ : Continuous ψ := S.state_continuous
  have hmass : Integrable mass radialMeasure :=
    (D.profile_continuous.mul ((hW.mul hCψ).pow 2).continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have herr : Integrable error radialMeasure :=
    ((D.profile_continuous.mul (hV.pow 2).continuousOn).mul (hCψ.pow 2).continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hW.continuousOn : ContinuousOn W (Icc (0 : ℝ) 1))
  have hder (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      deriv (fun x => W x * ψ x) r = V r * ψ r + W r * deriv ψ r := by
    change deriv (W * S.state) r = V r * S.state r + W r * deriv S.state r
    rw [((hWD r hr).mul (S.state_derivative r hr)).deriv, (S.state_derivative r hr).deriv]
  have hQm : AEStronglyMeasurable Q radialMeasure :=
    energy_density_aestronglyMeasurable (source_profile_integrable D).aemeasurable c _
      (hW.mul hCψ).measurable
  have hmem : ∀ᵐ r ∂radialMeasure, r ∈ Ioo (0 : ℝ) 1 := by
    rw [UV.ContinueCollarHSIdentity.radial_measure_eq_open]
    exact ae_restrict_mem measurableSet_Ioo
  have hQ : Integrable Q radialMeasure := by
    apply ((S.energy_integrable.const_mul (2 * C ^ 2)).add (herr.const_mul 2)).mono' hQm
    filter_upwards [hmem] with r hr
    rw [Real.norm_of_nonneg (weightedEnergyDensity_nonneg f c _ (D.profile_positive r hr).le)]
    exact multiplied_energy_bound f ψ W V c (D.profile_positive r hr).le
      (by simpa only [Real.norm_eq_abs] using hC r ⟨hr.1.le, hr.2.le⟩) (hder r hr)
  let P := fun r => W r ^ 2 * (ψ r * η r)
  have hP : ContinuousOn P (Icc (0 : ℝ) 1) :=
    (hW.pow 2).continuousOn.mul (weighted_flux_product_continuous ψ η hCψ
      S.state_zero S.state_one
      (fun r hr => (S.flux_derivative r hr).continuousAt.continuousWithinAt) S.flux_bound)
  have hPD (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt P (Q r - S.energy * mass r - error r) r := by
    convert ((hWD r hr).pow 2).mul ((S.state_derivative r hr).mul
      (S.flux_derivative r hr)) using 1
    dsimp only [Q, mass, error, ψ, η]
    rw [weightedEnergyDensity, hder r hr, (S.state_derivative r hr).deriv]
    simp only [ψ, Pi.mul_apply, Pi.pow_apply]
    field_simp [(D.profile_positive r hr).ne']
    ring
  have hQI : IntervalIntegrable Q volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hQ
  have hMI : IntervalIntegrable mass volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hmass
  have hRI : IntervalIntegrable error volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr herr
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hP hPD
    ((hQI.sub (hMI.const_mul S.energy)).sub hRI)
  simp only [P, ψ, S.state_zero, S.state_one, zero_mul, mul_zero, sub_self] at hFTC
  rw [intervalIntegral.integral_sub (hQI.sub (hMI.const_mul S.energy)) hRI,
    intervalIntegral.integral_sub hQI (hMI.const_mul S.energy),
    intervalIntegral.integral_const_mul] at hFTC
  simp only [intervalIntegral.integral_of_le zero_le_one] at hFTC
  refine ⟨hQ, ?_⟩
  change (∫ r, Q r ∂radialMeasure) =
    S.energy * (∫ r, mass r ∂radialMeasure) + ∫ r, error r ∂radialMeasure
  change (∫ r, Q r ∂radialMeasure) - S.energy * (∫ r, mass r ∂radialMeasure) -
    (∫ r, error r ∂radialMeasure) = 0 at hFTC
  linarith only [hFTC]

end UV.WeightedRadialSource

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted ground multiplier audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadialSource.source_profile_integrable,
    `UV.WeightedRadialSource.energy_density_aestronglyMeasurable,
    `UV.WeightedRadialSource.multiplied_energy_bound,
    `UV.WeightedRadialSource.weighted_ground_multiplier_identity]
  for name in roots do
    unless env.contains name do throwError "Missing weighted ground multiplier root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted ground multiplier axiom {dependency}"
  Lean.logInfo m!"Weighted ground multiplier roots passed: {roots.size}"
  Lean.logInfo m!"Weighted ground multiplier namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted ground multiplier transitive axioms: {state.axioms.toList}"
