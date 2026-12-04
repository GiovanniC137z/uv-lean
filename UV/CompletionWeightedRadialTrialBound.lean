import UV.CompletionWeightedRadialPreparedState
import UV.CompletionRadialSineTrial
import Lean.Util.CollectAxioms

/-! The literal source's profile-uniform ground-energy trial bound.

The outer interval is selected from the proved finite-action derivative
bound. Every Rayleigh comparison uses an actual compact smooth test.
The Dirichlet sine enters only through the proved limits of these tests;
no form-domain membership or Rayleigh identity for the nonsmooth
zero-extended sine is assumed.
-/

noncomputable section

open Set MeasureTheory Filter Real
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.ExpandedRadialOperator (radialTests)
open UV.WeightedRadial
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.RadialSineTrial
open scoped Topology ContDiff

namespace UV.WeightedRadialTrial

theorem smooth_test_outer_comparison (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r) (c h : ℝ)
    (hwindow : ∀ r ∈ Icc (1 - h) 1, (1 / 2 : ℝ) ≤ f r ∧ f r ≤ 3 / 2)
    (u : radialTests) (hs : tsupport (u : ℝ → ℝ) ⊆ Ioo (1 - h) 1) :
    (1 / 2 : ℝ) * mass u ≤ (∫ r, f r * (u r) ^ 2 ∂radialMeasure) ∧
      weightedEnergy f c u ≤ (3 / 2 : ℝ) * kinetic u + 2 * c ^ 2 * mass u := by
  have hU : Integrable (fun r => (u r) ^ 2) radialMeasure :=
    continuous_radial_integrable (u.property.1.continuous.pow 2)
  have hDu : Integrable (fun r => (deriv (u : ℝ → ℝ) r) ^ 2) radialMeasure :=
    continuous_radial_integrable ((u.property.1.continuous_deriv (by simp)).pow 2)
  have hfU : Integrable (fun r => f r * (u r) ^ 2) radialMeasure :=
    continuous_radial_integrable (hf.mul (u.property.1.continuous.pow 2))
  have hE : Integrable (weightedEnergyDensity f c u) radialMeasure :=
    continuous_radial_integrable (weightedEnergyDensity_test_continuous f hf hpos c u)
  constructor
  · have hpoint (r : ℝ) : (1 / 2 : ℝ) * (u r) ^ 2 ≤ f r * (u r) ^ 2 := by
      by_cases hr : r ∈ tsupport (u : ℝ → ℝ)
      · exact mul_le_mul_of_nonneg_right
          (hwindow r ⟨(hs hr).1.le, (hs hr).2.le⟩).1 (sq_nonneg _)
      · simp only [image_eq_zero_of_notMem_tsupport hr,
          zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, le_refl]
    have h := integral_mono (hU.const_mul (1 / 2 : ℝ)) hfU hpoint
    simpa only [integral_const_mul, mass] using h
  · have hpoint (r : ℝ) : weightedEnergyDensity f c u r ≤
        (3 / 2 : ℝ) * (deriv (u : ℝ → ℝ) r) ^ 2 + 2 * c ^ 2 * (u r) ^ 2 := by
      by_cases hr : r ∈ tsupport (u : ℝ → ℝ)
      · obtain ⟨hl, hu⟩ := hwindow r ⟨(hs hr).1.le, (hs hr).2.le⟩
        have hfp : 0 < f r := lt_of_lt_of_le (by norm_num) hl
        have hi : (f r)⁻¹ ≤ 2 :=
          (inv_le_comm₀ hfp (by norm_num : (0 : ℝ) < 2)).mpr
            (by simpa only [one_div] using hl)
        have hkin := mul_le_mul_of_nonneg_right hu (sq_nonneg (deriv (u : ℝ → ℝ) r))
        have hpot := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hi (sq_nonneg c)) (sq_nonneg (u r))
        dsimp only [weightedEnergyDensity]
        nlinarith
      · have hz := image_eq_zero_of_notMem_tsupport hr
        have hd : deriv (u : ℝ → ℝ) r = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hx => hr (radial_deriv_tsupport _ hx))
        simp only [weightedEnergyDensity, hz, hd,
          zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add, le_refl]
    have h := integral_mono hE
      ((hDu.const_mul (3 / 2 : ℝ)).add (hU.const_mul (2 * c ^ 2))) hpoint
    simp only [Pi.add_apply] at h
    simpa only [weightedEnergy, kinetic, mass,
      integral_add (hDu.const_mul (3 / 2 : ℝ)) (hU.const_mul (2 * c ^ 2)),
      integral_const_mul] using h

/-- A lowest-on-smooth-tests inequality alone suffices: transport the
actual sine approximants and take their explicit mass/kinetic limits. -/
theorem lowest_energy_le_outer_sine (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r) (c energy : ℝ) (henergy : 0 ≤ energy)
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hwindow : ∀ r ∈ Icc (1 - h) 1, (1 / 2 : ℝ) ≤ f r ∧ f r ≤ 3 / 2)
    (hlowest : ∀ u : radialTests,
      energy * (∫ r, f r * (u r) ^ 2 ∂radialMeasure) ≤ weightedEnergy f c u) :
    energy ≤ 3 * π ^ 2 / h ^ 2 + 4 * c ^ 2 := by
  have htest (t : ℝ) :
      energy * ((1 / 2 : ℝ) * (h * mass (unitSineTest t))) ≤
        (3 / 2 : ℝ) * (kinetic (unitSineTest t) / h) +
          2 * c ^ 2 * (h * mass (unitSineTest t)) := by
    let u := affineTest hh hh1 (unitSineTest t)
    have hs : tsupport (u : ℝ → ℝ) ⊆ Ioo (1 - h) 1 :=
      affineFunction_tsupport hh (unitSineTest t)
    obtain ⟨hm, he⟩ := smooth_test_outer_comparison f hf hpos c h hwindow u hs
    have H := ((mul_le_mul_of_nonneg_left hm henergy).trans (hlowest u)).trans he
    simpa only [u, affineTest_mass hh hh1, affineTest_kinetic hh hh1] using H
  have hleft := ((unitSineTest_mass_tendsto.const_mul h).const_mul (1 / 2 : ℝ)).const_mul energy
  have hright := ((unitSineTest_kinetic_tendsto.div_const h).const_mul (3 / 2 : ℝ)).add
    ((unitSineTest_mass_tendsto.const_mul h).const_mul (2 * c ^ 2))
  have hlim := le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall htest)
  have hmul := mul_le_mul_of_nonneg_right hlim (show (0 : ℝ) ≤ 4 / h by positivity)
  calc
    energy = (energy * ((1 / 2 : ℝ) * (h * (1 / 2)))) * (4 / h) := by
      field_simp [hh.ne']
      ring
    _ ≤ ((3 / 2 : ℝ) * ((π ^ 2 / 2) / h) +
        2 * c ^ 2 * (h * (1 / 2))) * (4 / h) := hmul
    _ = 3 * π ^ 2 / h ^ 2 + 4 * c ^ 2 := by
      field_simp [hh.ne']
      ring

end UV.WeightedRadialTrial

namespace UV.WeightedRadialSource

variable {f g : ℝ → ℝ} (D : SourceFiniteCurvatureProfile f g)
include D

/-- The source's actual C1 derivative, not an assumed Lipschitz estimate,
controls the deviation from the normalized outer boundary. -/
theorem source_profile_outer_deviation {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    |f r - 1| ≤ action f g * (1 - r) := by
  have hInt : IntervalIntegrable g volume r 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr.2]
    exact D.slope_continuous.mono (Icc_subset_Icc hr.1 le_rfl)
  have hFTC : (∫ s in r..1, g s) = 1 - f r := by
    simpa only [D.profile_one] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.2
        (D.profile_continuous.mono (Icc_subset_Icc hr.1 le_rfl))
        (fun s hs => D.profile_derivative s ⟨lt_of_le_of_lt hr.1 hs.1, hs.2⟩) hInt
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := r) (b := 1) (f := g) (C := action f g) (fun s hs => by
      rw [uIoc_of_le hr.2] at hs
      simpa only [Real.norm_eq_abs, action] using
        UV.WeightedRadialCurvature.slope_le_total_curvature_action (UV.WeightedRadialCurvatureSource.toIntegralData D)
          ⟨hr.1.trans hs.1.le, hs.2⟩)
  rw [hFTC, Real.norm_eq_abs, abs_sub_comm (1 : ℝ) (f r),
    abs_of_nonneg (sub_nonneg.mpr hr.2)] at hnorm
  exact hnorm

def sourceTrialWidth (f g : ℝ → ℝ) : ℝ := 1 / (2 * (1 + action f g))

theorem sourceTrialWidth_positive : 0 < sourceTrialWidth f g := by
  have hA := (action_positive D)
  unfold sourceTrialWidth
  positivity

theorem sourceTrialWidth_le_one : sourceTrialWidth f g ≤ 1 := by
  have hA := (action_positive D)
  have hden : 1 ≤ 2 * (1 + action f g) := by linarith
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hden
  simpa only [sourceTrialWidth, one_div_one] using h

theorem source_action_mul_trialWidth : action f g * sourceTrialWidth f g ≤ 1 / 2 := by
  have hA := (action_positive D)
  have hden : 0 < 2 * (1 + action f g) := by positivity
  unfold sourceTrialWidth
  rw [mul_one_div]
  apply (div_le_iff₀ hden).mpr
  nlinarith

/-- The uniform outer profile window follows from finite action and
normalization; it is not additional data on the profile. -/
theorem source_profile_outer_window {r : ℝ}
    (hr : r ∈ Icc (1 - sourceTrialWidth f g) 1) :
    (1 / 2 : ℝ) ≤ f r ∧ f r ≤ 3 / 2 := by
  have hr0 : 0 ≤ r := (sub_nonneg.mpr (sourceTrialWidth_le_one D)).trans hr.1
  have h := (source_profile_outer_deviation D) ⟨hr0, hr.2⟩
  have hw : 1 - r ≤ sourceTrialWidth f g := by linarith [hr.1]
  have hhalf : |f r - 1| ≤ 1 / 2 :=
    h.trans ((mul_le_mul_of_nonneg_left hw (action_positive D).le).trans
      (source_action_mul_trialWidth D))
  obtain ⟨hl, hu⟩ := abs_le.mp hhalf
  constructor <;> linarith

/-- Exact manuscript constant from the actual constructed ground state.
The single comparison input is its already derived lowest-on-tests field;
all approximants belong to the original smooth compact radial core. -/
theorem source_ground_energy_uniform (c : ℝ) (S : RadialGroundState f c) :
    S.energy ≤ 12 * π ^ 2 * (1 + action f g) ^ 2 + 4 * c ^ 2 := by
  let F := profileExtension f
  have hwin (r : ℝ) (hr : r ∈ Icc (1 - sourceTrialWidth f g) 1) :
      (1 / 2 : ℝ) ≤ F r ∧ F r ≤ 3 / 2 := by
    have hr0 : 0 ≤ r := (sub_nonneg.mpr (sourceTrialWidth_le_one D)).trans hr.1
    rw [show F r = f r from profileExtension_eq f ⟨hr0, hr.2⟩]
    exact (source_profile_outer_window D) hr
  have hlowest (u : radialTests) :
      S.energy * (∫ r, F r * (u r) ^ 2 ∂radialMeasure) ≤ weightedEnergy F c u := by
    have hmass : (∫ r, F r * (u r) ^ 2 ∂radialMeasure) =
        ∫ r, f r * (u r) ^ 2 ∂radialMeasure := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [show F r = f r from profileExtension_eq f ⟨hr.1.le, hr.2⟩]
    rw [hmass, show weightedEnergy F c u = weightedEnergy f c u from
      extension_energy_preserved f c u]
    exact S.lowest_on_tests u
  have H := UV.WeightedRadialTrial.lowest_energy_le_outer_sine F (extension_continuous D)
    (fun r hr => (extension_positive D) r hr.1) c S.energy S.energy_positive.le
    (sourceTrialWidth_positive D) (sourceTrialWidth_le_one D) hwin hlowest
  have halg : 3 * π ^ 2 / (sourceTrialWidth f g) ^ 2 + 4 * c ^ 2 =
      12 * π ^ 2 * (1 + action f g) ^ 2 + 4 * c ^ 2 := by
    have hA := (action_positive D)
    have hden : 2 * (1 + action f g) ≠ 0 := ne_of_gt (by positivity)
    unfold sourceTrialWidth
    field_simp [hden]
    ring
  exact H.trans_eq halg

end UV.WeightedRadialSource

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted radial trial-bound audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadialTrial.smooth_test_outer_comparison,
    `UV.WeightedRadialTrial.lowest_energy_le_outer_sine,
    `UV.WeightedRadialSource.source_profile_outer_deviation,
    `UV.WeightedRadialSource.sourceTrialWidth_positive,
    `UV.WeightedRadialSource.sourceTrialWidth_le_one,
    `UV.WeightedRadialSource.source_action_mul_trialWidth,
    `UV.WeightedRadialSource.source_profile_outer_window,
    `UV.WeightedRadialSource.source_ground_energy_uniform]
  for name in roots do
    unless env.contains name do throwError "Missing weighted radial trial-bound root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.WeightedRadialTrial).isPrefixOf name ||
        (`UV.WeightedRadialSource).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionWeightedRadialTrialBound"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted radial trial-bound axiom {dependency}"
  Lean.logInfo m!"Weighted radial trial-bound roots passed: {roots.size}"
  Lean.logInfo m!"Weighted radial trial-bound namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted radial trial-bound transitive axioms: {state.axioms.toList}"
