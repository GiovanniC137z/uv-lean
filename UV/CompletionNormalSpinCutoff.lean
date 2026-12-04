import UV.CompletionNormalSpinEndpoint
import UV.ExpandedRadialOperatorCutoffEnergy
import UV.CompletionFormCoreEnergyCriterion
import Lean.Util.CollectAxioms

/-! Smooth-core approximation of actual spin eigenvectors and energies.

The compact localization identity gives the test energy as the mode
energy times its cutoff mass, plus the squared cutoff derivative error.
The kernel-derived linear endpoint bounds dominate that error uniformly.
Consequently actual compact smooth tests approach each eigenvector with
its exact eigenenergy, without first putting the uncut eigenfunction in
the closed form domain.
-/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode (RealRadialL2 regularRadial regularRadial_coe)
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open UV.ExpandedRadialOperator (radialTests radialTestEmbedding radialCutoff
  radialCutoff_smooth radialCutoff_tsupport radialCutoff_deriv_mul_bound
  radialCutoff_deriv_eventually_zero transition_deriv_bounded cutoff_l2_tendsto)
open scoped Topology ContDiff InnerProductSpace

namespace UV.NormalSpin

private instance : IsFiniteMeasure radialMeasure :=
  ⟨by simp [radialMeasure, Real.volume_Ioc]⟩

theorem regularRadial_norm_sq (u : ℝ → ℝ) (hu : Continuous u) :
    ‖regularRadial u hu‖ ^ 2 = ∫ r, u r ^ 2 ∂radialMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [regularRadial_coe u hu] with r hr
  change regularRadial u hu r * regularRadial u hu r = _
  rw [hr, pow_two]

theorem cutoff_mass_tendsto (u : ℝ → ℝ) (hu : Continuous u) :
    Tendsto (fun t : ℝ => ∫ r, (radialCutoff t r * u r) ^ 2 ∂radialMeasure)
      atTop (𝓝 (∫ r, u r ^ 2 ∂radialMeasure)) := by
  have h := ((cutoff_l2_tendsto u hu).norm).pow 2
  simpa only [regularRadial_norm_sq] using h

theorem cutoff_error_tendsto (u : ℝ → ℝ) (hu : Continuous u)
    {M : ℝ} (hM : 0 ≤ M)
    (hleft : ∀ r ∈ Ioo (0 : ℝ) 1, |u r| ≤ M*r)
    (hright : ∀ r ∈ Ioo (0 : ℝ) 1, |u r| ≤ M*(1-r)) :
    Tendsto (fun t : ℝ => ∫ r, deriv (radialCutoff t) r ^ 2 * u r ^ 2 ∂radialMeasure)
      atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨C, hC, hCD⟩ := transition_deriv_bounded
  have hmem : ∀ᵐ r ∂radialMeasure, r ∈ Ioo (0 : ℝ) 1 := by
    rw [radial_measure_eq_open]
    exact ae_restrict_mem measurableSet_Ioo
  have hlim : Tendsto
      (fun t : ℝ => ∫ r, deriv (radialCutoff t) r ^ 2 * u r ^ 2 ∂radialMeasure)
      atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂radialMeasure)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (4*M*C)^2)
    · exact Eventually.of_forall fun t =>
        (((radialCutoff_smooth t).continuous_deriv (by simp)).pow 2 |>.mul
          (hu.pow 2)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      filter_upwards [hmem] with r hr
      have h := radialCutoff_deriv_mul_bound ht hM hC hCD (hleft r hr) (hright r hr)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
        ← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    · exact integrable_const _
    · filter_upwards [hmem] with r hr
      apply tendsto_const_nhds.congr'
      filter_upwards [radialCutoff_deriv_eventually_zero hr] with t ht
      simp only [ht, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul]
  simpa only [integral_zero] using hlim

theorem localized_mode_energy_tendsto {ν E : ℝ} {u g : ℝ → ℝ}
    (hmode : ClassicalMode ν E u g) (hC : Continuous u) {M : ℝ} (hM : 0 ≤ M)
    (hleft : ∀ r ∈ Ioo (0 : ℝ) 1, |u r| ≤ M*r)
    (hright : ∀ r ∈ Ioo (0 : ℝ) 1, |u r| ≤ M*(1-r)) :
    Tendsto (fun t : ℝ => radialEnergy ν (fun r => radialCutoff t r * u r))
      atTop (𝓝 (E * (∫ r, u r ^ 2 ∂radialMeasure))) := by
  have h := ((cutoff_mass_tendsto u hC).const_mul E).add
    (cutoff_error_tendsto u hC hM hleft hright)
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (localized_mode_energy hmode (radialCutoff_smooth t) (radialCutoff_tsupport ht)).symm

def spinEnergyPairs (ν : ℝ) : Set (RealRadialL2 × ℝ) :=
  UV.PositiveInverseForm.energyPairs radialTestEmbedding (fun u => radialEnergy ν u)

theorem greenOperator_eigenmode_energy_pair_in_closure {ν e : ℝ}
    (hν : 0 < ν) (he : e ≠ 0) (f : RealRadialL2)
    (hef : greenOperator hν f = e • f) :
    (f, e⁻¹ * ‖f‖ ^ 2) ∈ closure (spinEnergyPairs ν) := by
  obtain ⟨u, g, M, hC, hmode, hfu, hM, hleft, hright⟩ :=
    greenOperator_mode_endpoint_data hν he f hef
  have hrep : regularRadial u hC = f := by
    apply Lp.ext
    filter_upwards [regularRadial_coe u hC, hfu] with r hr hs
    exact hr.trans hs.symm
  have hE := localized_mode_energy_tendsto hmode hC hM hleft hright
  rw [← regularRadial_norm_sq u hC, hrep] at hE
  have hL := cutoff_l2_tendsto u hC
  rw [hrep] at hL
  apply isClosed_closure.mem_of_tendsto (hL.prodMk_nhds hE)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  apply subset_closure
  let test : radialTests := ⟨fun r => radialCutoff t r*u r,
    localized_mode_test hmode (radialCutoff_smooth t) (radialCutoff_tsupport ht)⟩
  exact ⟨test, rfl⟩

end UV.NormalSpin

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Normal spin cutoff energy audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.NormalSpin.regularRadial_norm_sq,
    `UV.NormalSpin.cutoff_mass_tendsto,
    `UV.NormalSpin.cutoff_error_tendsto,
    `UV.NormalSpin.localized_mode_energy_tendsto,
    `UV.NormalSpin.greenOperator_eigenmode_energy_pair_in_closure]
  for name in roots do
    unless env.contains name do throwError "Missing normal spin cutoff energy root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved normal spin cutoff energy axiom {dependency}"
  Lean.logInfo m!"Normal spin cutoff energy roots passed: {roots.size}"
  Lean.logInfo m!"Normal spin cutoff energy namespace audit passed: {names.length}"
  Lean.logInfo m!"Normal spin cutoff energy transitive axioms: {state.axioms.toList}"
