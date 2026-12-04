import UV.CompletionWeightedRadialModeEnergy
import UV.ExpandedRadialOperatorCutoffEnergy
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Lean.Util.CollectAxioms

/-! Actual endpoint cutoff estimates for a variable finite-action profile.
Only the square-root-weighted state needs linear endpoint bounds. The
unweighted derivative of the state may be singular at the tip.
-/

noncomputable section
open MeasureTheory Set Real Filter
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open UV.ExpandedRadialOperator (radialCutoff radialCutoff_smooth radialCutoff_nonneg
  radialCutoff_le_one radialCutoff_eventually_one radialCutoff_deriv_eventually_zero
  radialCutoff_deriv_mul_bound transition_deriv_bounded)
open scoped Topology InnerProductSpace

namespace UV.WeightedRadial

private instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure, Real.volume_Ioc]⟩

theorem bounded_flux_outer_linear (f ψ η : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (hψ : Continuous ψ) (h1 : ψ 1 = 0)
    (hD : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ ((f r)⁻¹ * η r) r)
    {K : ℝ} (hK : 0 ≤ K) (hη : ∀ r ∈ Ioo (0 : ℝ) 1, |η r| ≤ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Ioo (0 : ℝ) 1, |ψ r| ≤ M * (1 - r) := by
  obtain ⟨U, hU⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hψ.continuousOn : ContinuousOn ψ (Icc (0 : ℝ) 1))
  have hU0 : 0 ≤ U := (norm_nonneg (ψ 0)).trans (hU 0 ⟨le_rfl, zero_le_one⟩)
  have hInv : ContinuousOn (fun r => (f r)⁻¹) (Icc (1 / 2 : ℝ) 1) :=
    (profile_inverse_continuousOn f hf hpos).mono fun _ hr =>
      (by norm_num : (0 : ℝ) < 1 / 2).trans_le hr.1
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hInv
  have hN0 : 0 ≤ N := (norm_nonneg ((f 1)⁻¹)).trans (hN 1 ⟨by norm_num, le_rfl⟩)
  refine ⟨max (N * K) (2 * U), le_max_of_le_left (mul_nonneg hN0 hK), ?_⟩
  intro r hr
  by_cases hhalf : (1 / 2 : ℝ) ≤ r
  · have hseg := norm_image_sub_le_of_norm_deriv_right_le_segment
      (hψ.continuousOn : ContinuousOn ψ (Icc r 1))
      (fun x hx => (hD x ⟨hr.1.trans_le hx.1, hx.2⟩).hasDerivWithinAt)
      (C := N * K) (fun x hx => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul
          (by simpa only [Real.norm_eq_abs] using hN x ⟨hhalf.trans hx.1, hx.2.le⟩)
          (hη x ⟨hr.1.trans_le hx.1, hx.2⟩) (abs_nonneg _) hN0)
      1 ⟨hr.2.le, le_rfl⟩
    have hlin : |ψ r| ≤ (N * K) * (1 - r) := by
      simpa only [h1, zero_sub, norm_neg, Real.norm_eq_abs] using hseg
    exact hlin.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (sub_nonneg.mpr hr.2.le))
  · have hub : |ψ r| ≤ U := by
      simpa only [Real.norm_eq_abs] using hU r ⟨hr.1.le, hr.2.le⟩
    have hrh : r < 1 / 2 := lt_of_not_ge hhalf
    calc
      _ ≤ U := hub
      _ ≤ (2 * U) * (1 - r) := by nlinarith [mul_nonneg hU0 (sub_nonneg.mpr hrh.le)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hr.2.le)

theorem weighted_state_endpoint_linear (f ψ η : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (hψ : Continuous ψ) (h1 : ψ 1 = 0)
    (hD : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ ((f r)⁻¹ * η r) r)
    {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hfA : ∀ r ∈ Ioo (0 : ℝ) 1, f r ≤ A * r ^ 3)
    (hη : ∀ r ∈ Ioo (0 : ℝ) 1, |η r| ≤ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Ioo (0 : ℝ) 1,
      |sqrt (f r) * ψ r| ≤ M * r ∧ |sqrt (f r) * ψ r| ≤ M * (1 - r) := by
  obtain ⟨U, hU⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hψ.continuousOn : ContinuousOn ψ (Icc (0 : ℝ) 1))
  have hU0 : 0 ≤ U := (norm_nonneg (ψ 0)).trans (hU 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨V, hV0, hV⟩ := bounded_flux_outer_linear f ψ η hf hpos hψ h1 hD hK hη
  let M := sqrt A * max U V
  have hM : 0 ≤ M := mul_nonneg (sqrt_nonneg A) (le_max_of_le_left hU0)
  refine ⟨M, hM, ?_⟩
  intro r hr
  have hr3 : r ^ 3 ≤ r ^ 2 := by nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr.2.le)]
  have hsqrt : sqrt (f r) ≤ sqrt A * r := by
    have h := sqrt_le_sqrt ((hfA r hr).trans (mul_le_mul_of_nonneg_left hr3 hA))
    simpa only [Real.sqrt_mul hA, Real.sqrt_sq_eq_abs, abs_of_pos hr.1] using h
  have hsqrtA : sqrt (f r) ≤ sqrt A :=
    hsqrt.trans (mul_le_of_le_one_right (sqrt_nonneg _) hr.2.le)
  have hu : |ψ r| ≤ max U V := (show |ψ r| ≤ U by
    simpa only [Real.norm_eq_abs] using hU r ⟨hr.1.le, hr.2.le⟩).trans (le_max_left _ _)
  have hv : |ψ r| ≤ max U V * (1 - r) :=
    (hV r hr).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hr.2.le))
  rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  constructor
  · calc
      _ ≤ (sqrt A * r) * max U V := mul_le_mul hsqrt hu (abs_nonneg _) (mul_nonneg (sqrt_nonneg _) hr.1.le)
      _ = M * r := by dsimp only [M]; ring
  · calc
      _ ≤ sqrt A * (max U V * (1 - r)) := mul_le_mul hsqrtA hv (abs_nonneg _) (sqrt_nonneg A)
      _ = M * (1 - r) := by dsimp only [M]; ring

theorem weightedEnergyDensity_measurable (f ψ : ℝ → ℝ) (hf : Measurable f)
    (hψ : Measurable ψ) (c : ℝ) : Measurable (weightedEnergyDensity f c ψ) :=
  (hf.mul ((measurable_deriv ψ).pow_const 2)).add
    ((measurable_const.mul hf.inv).mul (hψ.pow_const 2))

/-- The actual cutoffs converge in the literal energy. The derivative
majorant is obtained from the weighted state, not a false boundedness
claim about the unweighted radial derivative. -/
theorem weighted_cutoff_energy_tendsto (f ψ : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r) (hψ : Continuous ψ)
    (hD : ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ ψ r)
    (c : ℝ) (hE : Integrable (weightedEnergyDensity f c ψ) radialMeasure)
    {M : ℝ} (hM : 0 ≤ M)
    (hleft : ∀ r ∈ Ioo (0 : ℝ) 1, |sqrt (f r) * ψ r| ≤ M * r)
    (hright : ∀ r ∈ Ioo (0 : ℝ) 1, |sqrt (f r) * ψ r| ≤ M * (1 - r)) :
    Tendsto (fun t : ℝ => weightedEnergy f c (fun r => radialCutoff t r * ψ r))
      atTop (𝓝 (weightedEnergy f c ψ)) := by
  obtain ⟨C, hC, hCD⟩ := transition_deriv_bounded
  let K := 4 * M * C
  have hmem : ∀ᵐ r ∂radialMeasure, r ∈ Ioo (0 : ℝ) 1 := by
    rw [radial_measure_eq_open]
    exact ae_restrict_mem measurableSet_Ioo
  have hder (t r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      deriv (fun x => radialCutoff t x * ψ x) r =
        deriv (radialCutoff t) r * ψ r + radialCutoff t r * deriv ψ r :=
    (((radialCutoff_smooth t).differentiable (by simp)).differentiableAt.hasDerivAt.mul
      (hD r hr).hasDerivAt).deriv
  have hB (t : ℝ) (ht : 0 ≤ t) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      f r * (deriv (radialCutoff t) r * ψ r) ^ 2 ≤ K ^ 2 := by
    have h := radialCutoff_deriv_mul_bound ht hM hC hCD (hleft r hr) (hright r hr)
    have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hs
    convert hs using 1
    calc
      _ = (sqrt (f r)) ^ 2 * (deriv (radialCutoff t) r * ψ r) ^ 2 := by
        rw [Real.sq_sqrt (hpos r hr).le]
      _ = _ := by ring
  unfold weightedEnergy
  apply tendsto_integral_filter_of_dominated_convergence
    (fun r => 2 * K ^ 2 + 2 * weightedEnergyDensity f c ψ r)
  · filter_upwards with t
    exact (weightedEnergyDensity_measurable f _ hf.measurable
      ((radialCutoff_smooth t).continuous.mul hψ).measurable c).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    filter_upwards [hmem] with r hr
    have hfp := (hpos r hr).le
    have hχ0 := radialCutoff_nonneg t r
    have hχ1 := radialCutoff_le_one t r
    have hχ2 : (radialCutoff t r) ^ 2 ≤ 1 := pow_le_one₀ hχ0 hχ1
    have hgrad : f r * (radialCutoff t r * deriv ψ r) ^ 2 ≤ f r * (deriv ψ r) ^ 2 := by
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left hχ2 (mul_nonneg hfp (sq_nonneg (deriv ψ r)))]
    have hpot : c ^ 2 * (f r)⁻¹ * (radialCutoff t r * ψ r) ^ 2 ≤
        c ^ 2 * (f r)⁻¹ * (ψ r) ^ 2 := by
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left hχ2
        (mul_nonneg (mul_nonneg (sq_nonneg c) (inv_nonneg.mpr hfp)) (sq_nonneg (ψ r)))]
    rw [Real.norm_of_nonneg (weightedEnergyDensity_nonneg f c _ hfp)]
    rw [weightedEnergyDensity, hder t r hr]
    have hcross := mul_nonneg hfp
      (sq_nonneg (deriv (radialCutoff t) r * ψ r - radialCutoff t r * deriv ψ r))
    have hbase : 0 ≤ c ^ 2 * (f r)⁻¹ * (ψ r) ^ 2 := by positivity
    dsimp only [weightedEnergyDensity]
    nlinarith [hB t ht r hr]
  · exact (integrable_const _).add (hE.const_mul 2)
  · filter_upwards [hmem] with r hr
    apply tendsto_const_nhds.congr'
    filter_upwards [radialCutoff_eventually_one hr, radialCutoff_deriv_eventually_zero hr]
      with t ht hdt
    simp only [weightedEnergyDensity, hder t r hr, ht, hdt, zero_mul, one_mul, zero_add]

end UV.WeightedRadial

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted cutoff audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadial.bounded_flux_outer_linear,
    `UV.WeightedRadial.weighted_state_endpoint_linear,
    `UV.WeightedRadial.weightedEnergyDensity_measurable,
    `UV.WeightedRadial.weighted_cutoff_energy_tendsto]
  for name in roots do
    unless env.contains name do throwError "Missing weighted cutoff root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted cutoff axiom {dependency}"
  Lean.logInfo m!"Weighted cutoff roots passed: {roots.size}"
  Lean.logInfo m!"Weighted cutoff namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted cutoff transitive axioms: {state.axioms.toList}"
