import UV.CompletionWeightedRadialCutoff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Lean.Util.CollectAxioms

/-! Actual compact smooth sine trials and their affine transport.

The unit-interval sine is used only as the limit of literal members of the
original smooth test core. Its mass and kinetic energy are computed from
the elementary sine/cosine integrals. Affine transport then places the
same tests inside an arbitrary outer interval of length h.
-/

noncomputable section

open Set MeasureTheory Filter Real
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open UV.ExpandedRadialOperator (radialTests radialCutoff radialCutoff_smooth
  radialCutoff_tsupport radialCutoff_nonneg radialCutoff_le_one radialCutoff_eventually_one)
open UV.WeightedRadial (weightedEnergy weightedEnergyDensity
  weighted_cutoff_energy_tendsto radial_deriv_tsupport)
open scoped Topology ContDiff

namespace UV.RadialSineTrial

private instance : IsFiniteMeasure radialMeasure :=
  ⟨by simp [radialMeasure, Real.volume_Ioc]⟩

def mass (u : ℝ → ℝ) : ℝ := ∫ r, (u r) ^ 2 ∂radialMeasure

def kinetic (u : ℝ → ℝ) : ℝ := ∫ r, (deriv u r) ^ 2 ∂radialMeasure

theorem radial_integral_eq_unit_interval (v : ℝ → ℝ) :
    (∫ r, v r ∂radialMeasure) = ∫ r in (0 : ℝ)..1, v r := by
  exact (intervalIntegral.integral_of_le zero_le_one).symm

theorem continuous_radial_integrable {v : ℝ → ℝ} (hv : Continuous v) :
    Integrable v radialMeasure := by
  exact hv.integrableOn_Icc.mono_set Ioc_subset_Icc_self

def unitSine (r : ℝ) : ℝ := sin (π * r)

theorem unitSine_smooth : ContDiff ℝ ∞ unitSine :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

theorem unitSine_hasDerivAt (r : ℝ) :
    HasDerivAt unitSine (π * cos (π * r)) r := by
  convert (Real.hasDerivAt_sin (π * r)).comp r
    ((hasDerivAt_id r).const_mul π) using 1
  simp only [mul_one, mul_comm]

theorem unitSine_deriv (r : ℝ) : deriv unitSine r = π * cos (π * r) :=
  (unitSine_hasDerivAt r).deriv

theorem unitSine_mass : mass unitSine = 1 / 2 := by
  have h := intervalIntegral.mul_integral_comp_mul_left
    (f := fun x : ℝ => sin x ^ 2) (a := 0) (b := 1) π
  have hcalc : π * mass unitSine = π / 2 := by
    simpa [mass, radial_integral_eq_unit_interval, unitSine] using h
  apply mul_left_cancel₀ Real.pi_ne_zero
  linarith only [hcalc]

theorem unitSine_kinetic : kinetic unitSine = π ^ 2 / 2 := by
  have h := intervalIntegral.mul_integral_comp_mul_left
    (f := fun x : ℝ => cos x ^ 2) (a := 0) (b := 1) π
  have hcos : (∫ r, cos (π * r) ^ 2 ∂radialMeasure) = 1 / 2 := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    rw [radial_integral_eq_unit_interval]
    have hc : π * (∫ r in (0 : ℝ)..1, cos (π * r) ^ 2) = π / 2 := by simpa using h
    linarith only [hc]
  simp only [kinetic, unitSine_deriv, mul_pow, integral_const_mul, hcos]
  ring

theorem unitSine_left_linear {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    |unitSine r| ≤ π * r := by
  simpa only [unitSine, abs_of_pos (mul_pos Real.pi_pos hr.1)] using
    (Real.abs_sin_le_abs (x := π * r))

theorem unitSine_right_linear {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    |unitSine r| ≤ π * (1 - r) := by
  have hid : sin (π * (1 - r)) = unitSine r := by
    rw [mul_sub, mul_one, Real.sin_pi_sub]
    rfl
  have h := Real.abs_sin_le_abs (x := π * (1 - r))
  rw [hid, abs_of_pos (mul_pos Real.pi_pos (sub_pos.mpr hr.2))] at h
  exact h

/-- Every approximant is an actual smooth compact-interior radial test. -/
def unitSineTest (t : ℝ) : radialTests :=
  ⟨fun r => radialCutoff (max 1 t) r * unitSine r,
    (radialCutoff_smooth _).mul unitSine_smooth,
    tsupport_mul_subset_left.trans (radialCutoff_tsupport
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))⟩

theorem unitSineTest_mass_tendsto :
    Tendsto (fun t : ℝ => mass (unitSineTest t)) atTop (𝓝 (1 / 2)) := by
  have hmem : ∀ᵐ r ∂radialMeasure, r ∈ Ioo (0 : ℝ) 1 := by
    rw [radial_measure_eq_open]
    exact ae_restrict_mem measurableSet_Ioo
  have hlim : Tendsto (fun t : ℝ =>
      ∫ r, (radialCutoff t r * unitSine r) ^ 2 ∂radialMeasure)
      atTop (𝓝 (mass unitSine)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
    · filter_upwards with t
      exact (((radialCutoff_smooth t).continuous.mul unitSine_smooth.continuous).pow 2).aestronglyMeasurable
    · filter_upwards with t
      filter_upwards with r
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
      have hχ : (radialCutoff t r) ^ 2 ≤ 1 :=
        pow_le_one₀ (radialCutoff_nonneg t r) (radialCutoff_le_one t r)
      have hs : (unitSine r) ^ 2 ≤ 1 := by
        have h := Real.sin_sq_add_cos_sq (π * r)
        dsimp only [unitSine]
        nlinarith [sq_nonneg (cos (π * r))]
      exact (mul_le_mul_of_nonneg_right hχ (sq_nonneg _)).trans
        (by simpa only [one_mul] using hs)
    · exact integrable_const _
    · filter_upwards [hmem] with r hr
      apply tendsto_const_nhds.congr'
      filter_upwards [radialCutoff_eventually_one hr] with t ht
      simp only [ht, one_mul]
  have hmax : ∀ᶠ t : ℝ in atTop, max 1 t = t :=
    (eventually_ge_atTop (1 : ℝ)).mono fun _ ht => max_eq_right ht
  rw [unitSine_mass] at hlim
  apply hlim.congr'
  filter_upwards [hmax] with t ht
  simp only [mass, unitSineTest, ht]

theorem unitSineTest_kinetic_tendsto :
    Tendsto (fun t : ℝ => kinetic (unitSineTest t)) atTop (𝓝 (π ^ 2 / 2)) := by
  have hE : Integrable (weightedEnergyDensity (fun _ => 1) 0 unitSine) radialMeasure := by
    have hd := unitSine_smooth.continuous_deriv (by simp)
    change Integrable (fun r => 1 * deriv unitSine r ^ 2 + 0 ^ 2 * (1 : ℝ)⁻¹ * unitSine r ^ 2) radialMeasure
    simpa only [one_mul, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_mul, add_zero] using continuous_radial_integrable (hd.pow 2)
  have heq (u : ℝ → ℝ) : weightedEnergy (fun _ => 1) 0 u = kinetic u := by
    simp only [weightedEnergy, weightedEnergyDensity, kinetic, one_mul,
      zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero]
  have hlim := weighted_cutoff_energy_tendsto (fun _ => 1) unitSine continuous_const
    (fun _ _ => zero_lt_one) unitSine_smooth.continuous
    (fun r _ => (unitSine_hasDerivAt r).differentiableAt) 0 hE Real.pi_pos.le
    (fun r hr => by simpa only [sqrt_one, one_mul] using unitSine_left_linear hr)
    (fun r hr => by simpa only [sqrt_one, one_mul] using unitSine_right_linear hr)
  simp only [heq, unitSine_kinetic] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  simp only [unitSineTest, max_eq_right ht]

def affineFunction (h : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  u ((r - (1 - h)) / h)

theorem affineFunction_tsupport {h : ℝ} (hh : 0 < h) (u : radialTests) :
    tsupport (affineFunction h u) ⊆ Ioo (1 - h) 1 := by
  have hsub : tsupport (affineFunction h u) ⊆
      (fun r : ℝ => (r - (1 - h)) / h) ⁻¹' tsupport (u : ℝ → ℝ) := by
    apply closure_minimal _ ((isClosed_tsupport (u : ℝ → ℝ)).preimage
      ((continuous_id.sub continuous_const).div_const h))
    intro r hr
    exact subset_tsupport (u : ℝ → ℝ) hr
  intro r hr
  have hx := u.property.2 (hsub hr)
  have hl := (lt_div_iff₀ hh).mp hx.1
  have hu := (div_lt_iff₀ hh).mp hx.2
  constructor <;> linarith

def affineTest {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (u : radialTests) : radialTests :=
  ⟨affineFunction h u,
    u.property.1.comp ((contDiff_id.sub contDiff_const).div_const h), by
      intro r hr
      have hs := affineFunction_tsupport hh u hr
      exact ⟨lt_of_le_of_lt (sub_nonneg.mpr hh1) hs.1, hs.2⟩⟩

theorem affineFunction_deriv {h : ℝ} (u : radialTests) (r : ℝ) :
    deriv (affineFunction h u) r = deriv (u : ℝ → ℝ) ((r - (1 - h)) / h) / h := by
  have hu := ((u.property.1.differentiable (by simp)).differentiableAt
    (x := (r - (1 - h)) / h)).hasDerivAt
  have h := hu.comp r (((hasDerivAt_id r).sub_const (1 - h)).div_const h)
  simpa only [affineFunction, Function.comp_def, id_eq, one_mul, div_eq_mul_inv] using h.deriv

theorem affine_interval_integral {h : ℝ} (hh : 0 < h) (v : ℝ → ℝ) :
    (∫ r in (1 - h)..1, v ((r - (1 - h)) / h)) =
      h * ∫ r in (0 : ℝ)..1, v r := by
  rw [intervalIntegral.integral_comp_sub_right (fun r => v (r / h)) (1 - h)]
  rw [sub_self, sub_sub_cancel, intervalIntegral.integral_comp_div v hh.ne']
  simp only [zero_div, div_self hh.ne', smul_eq_mul]

theorem radial_integral_eq_outer_interval {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (v : ℝ → ℝ) (hv : tsupport v ⊆ Ioo (1 - h) 1) :
    (∫ r, v r ∂radialMeasure) = ∫ r in (1 - h)..1, v r := by
  rw [intervalIntegral.integral_of_le (by linarith : 1 - h ≤ 1)]
  change (∫ r in Ioc (0 : ℝ) 1, v r) = _
  apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc
    (fun r hr => ⟨lt_of_le_of_lt (sub_nonneg.mpr hh1) hr.1, hr.2⟩)
  intro r hr
  exact image_eq_zero_of_notMem_tsupport
    (fun hs => hr.2 ⟨(hv hs).1, (hv hs).2.le⟩)

theorem affineTest_mass {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (u : radialTests) :
    mass (affineTest hh hh1 u) = h * mass u := by
  unfold mass
  rw [radial_integral_eq_outer_interval hh hh1 _
    ((show tsupport (fun r => ((affineTest hh hh1 u : ℝ → ℝ) r) ^ 2) ⊆
        tsupport (affineFunction h u) by
      simp only [pow_two]
      exact tsupport_mul_subset_left).trans (affineFunction_tsupport hh u))]
  change (∫ r in (1 - h)..1, ((u : ℝ → ℝ) ((r - (1 - h)) / h)) ^ 2) = _
  rw [affine_interval_integral hh (fun r => ((u : ℝ → ℝ) r) ^ 2), radial_integral_eq_unit_interval]

theorem affineTest_kinetic {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (u : radialTests) :
    kinetic (affineTest hh hh1 u) = kinetic u / h := by
  unfold kinetic
  have hs : tsupport (fun r => (deriv (affineFunction h u) r) ^ 2) ⊆
      Ioo (1 - h) 1 := by
    have hpow : tsupport (fun r => (deriv (affineFunction h u) r) ^ 2) ⊆
        tsupport (deriv (affineFunction h u)) := by
      simp only [pow_two]
      exact tsupport_mul_subset_left
    exact hpow.trans ((radial_deriv_tsupport _).trans (affineFunction_tsupport hh u))
  change (∫ r, deriv (affineFunction h u) r ^ 2 ∂radialMeasure) = _
  rw [radial_integral_eq_outer_interval hh hh1 _ hs]
  simp only [affineFunction_deriv, div_pow]
  rw [intervalIntegral.integral_div,
    affine_interval_integral hh (fun r => (deriv (u : ℝ → ℝ) r) ^ 2),
    radial_integral_eq_unit_interval]
  field_simp [hh.ne']


end UV.RadialSineTrial

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Radial sine-trial audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RadialSineTrial.radial_integral_eq_unit_interval,
    `UV.RadialSineTrial.continuous_radial_integrable,
    `UV.RadialSineTrial.unitSine_smooth,
    `UV.RadialSineTrial.unitSine_hasDerivAt,
    `UV.RadialSineTrial.unitSine_deriv,
    `UV.RadialSineTrial.unitSine_mass,
    `UV.RadialSineTrial.unitSine_kinetic,
    `UV.RadialSineTrial.unitSine_left_linear,
    `UV.RadialSineTrial.unitSine_right_linear,
    `UV.RadialSineTrial.unitSineTest_mass_tendsto,
    `UV.RadialSineTrial.unitSineTest_kinetic_tendsto,
    `UV.RadialSineTrial.affineFunction_tsupport,
    `UV.RadialSineTrial.affineFunction_deriv,
    `UV.RadialSineTrial.affine_interval_integral,
    `UV.RadialSineTrial.radial_integral_eq_outer_interval,
    `UV.RadialSineTrial.affineTest_mass,
    `UV.RadialSineTrial.affineTest_kinetic]
  for name in roots do
    unless env.contains name do throwError "Missing radial sine-trial root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RadialSineTrial).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRadialSineTrial"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved radial sine-trial axiom {dependency}"
  Lean.logInfo m!"Radial sine-trial roots passed: {roots.size}"
  Lean.logInfo m!"Radial sine-trial namespace audit passed: {names.length}"
  Lean.logInfo m!"Radial sine-trial transitive axioms: {state.axioms.toList}"
