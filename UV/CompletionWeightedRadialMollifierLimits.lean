import UV.CompletionWeightedRadialMollifier
import Lean.Util.CollectAxioms

/-! Strong weighted L2 and energy convergence of the actual mollifiers.
The centrifugal weight is bounded only on the common compact support;
no positive lower bound for the profile at the tip is assumed.
-/

noncomputable section
open MeasureTheory Set Real Filter
open UV.CollarEigenmode (RealRadialL2 regularRadial regularRadial_coe)
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology InnerProductSpace ContDiff

namespace UV.WeightedRadial

def weightedStateVector (f : ℝ → ℝ) (hf : Continuous f)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) : RealRadialL2 :=
  regularRadial (fun r => sqrt (f r) * ψ r) (hf.sqrt.mul hψ)

theorem weightedStateVector_coe (f : ℝ → ℝ) (hf : Continuous f)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    ∀ᵐ r ∂radialMeasure, weightedStateVector f hf ψ hψ r = sqrt (f r) * ψ r :=
  regularRadial_coe _ _

theorem weightedStateVector_norm_sub_sq (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r)
    (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v) :
    ‖weightedStateVector f hf u hu - weightedStateVector f hf v hv‖ ^ 2 =
      ∫ r, f r * (u r - v r) ^ 2 ∂radialMeasure := by
  apply weighted_representative_norm_sq f (fun r => u r - v r) hpos
  filter_upwards [weightedStateVector_coe f hf u hu, weightedStateVector_coe f hf v hv,
    Lp.coeFn_sub (weightedStateVector f hf u hu) (weightedStateVector f hf v hv)]
    with r hU hV hsub
  rw [hsub]
  change weightedStateVector f hf u hu r - weightedStateVector f hf v hv r = _
  rw [hU, hV]
  ring

theorem weightedStateVector_tendsto_of_bounded (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r)
    (u : ℝ → ℝ) (hu : Continuous u) (v : ℕ → ℝ → ℝ)
    (hv : ∀ n, Continuous (v n)) {C : ℝ}
    (hU : ∀ r, |u r| ≤ C) (hV : ∀ n r, |v n r| ≤ C)
    (hlim : ∀ r, Tendsto (fun n => v n r) atTop (𝓝 (u r))) :
    Tendsto (fun n => weightedStateVector f hf (v n) (hv n)) atTop
      (𝓝 (weightedStateVector f hf u hu)) := by
  have hInt : Tendsto (fun n => ∫ r, f r * (v n r - u r) ^ 2 ∂radialMeasure)
      atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂radialMeasure)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun r => f r * (2 * C) ^ 2)
    · filter_upwards with n
      exact (hf.mul (((hv n).sub hu).pow 2)).aestronglyMeasurable
    · filter_upwards with n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hfp := (hpos r hr.1).le
      have habs : |v n r - u r| ≤ 2 * C :=
        (abs_sub _ _).trans ((add_le_add (hV n r) (hU r)).trans_eq (by ring))
      rw [Real.norm_of_nonneg (mul_nonneg hfp (sq_nonneg _)), ← sq_abs (v n r - u r)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) habs 2) hfp
    · exact (hf.mul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · filter_upwards with r
      simpa only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero] using
        (((hlim r).sub_const (u r)).pow 2).const_mul (f r)
  have hnorm : Tendsto
      (fun n => ‖weightedStateVector f hf (v n) (hv n) - weightedStateVector f hf u hu‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [weightedStateVector_norm_sub_sq f hf hpos, integral_zero] using hInt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hnorm
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hs

theorem weighted_energy_tendsto_on_compact (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (c : ℝ)
    (u : ℝ → ℝ) (v : ℕ → ℝ → ℝ) (hv : ∀ n, Continuous (v n))
    {a b U D : ℝ} (ha : 0 < a)
    (hs : ∀ n, tsupport (v n) ⊆ Icc a b)
    (hU : ∀ n r, |v n r| ≤ U) (hD : ∀ n r, |deriv (v n) r| ≤ D)
    (hlim : ∀ r, Tendsto (fun n => v n r) atTop (𝓝 (u r)))
    (hdlim : ∀ r, Tendsto (fun n => deriv (v n) r) atTop (𝓝 (deriv u r))) :
    Tendsto (fun n => weightedEnergy f c (v n)) atTop (𝓝 (weightedEnergy f c u)) := by
  let Q := fun r => f r * D ^ 2 + c ^ 2 * (f r)⁻¹ * U ^ 2
  have hQ : ContinuousOn Q (Icc a b) :=
    (hf.continuousOn.mul continuousOn_const).add
      ((continuousOn_const.mul (hf.continuousOn.inv₀ fun r hr =>
        (hpos r (ha.trans_le hr.1)).ne')).mul continuousOn_const)
  have hQI : Integrable (fun r => (Icc a b).indicator Q r) radialMeasure := by
    have hI : Integrable (fun r => (Icc a b).indicator Q r) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr hQ.integrableOn_Icc
    exact hI.mono_measure Measure.restrict_le_self
  unfold weightedEnergy
  apply tendsto_integral_filter_of_dominated_convergence ((Icc a b).indicator Q)
  · filter_upwards with n
    exact (weightedEnergyDensity_measurable f (v n) hf.measurable (hv n).measurable c).aestronglyMeasurable
  · filter_upwards with n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hfp := (hpos r hr.1).le
    rw [Real.norm_of_nonneg (weightedEnergyDensity_nonneg f c (v n) hfp)]
    by_cases hk : r ∈ Icc a b
    · rw [Set.indicator_of_mem hk]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hD n r) 2) hfp
      · exact mul_le_mul_of_nonneg_left
          (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hU n r) 2)
          (mul_nonneg (sq_nonneg c) (inv_nonneg.mpr hfp))
    · have hz : v n r = 0 := image_eq_zero_of_notMem_tsupport (fun h => hk (hs n h))
      have hdz : deriv (v n) r = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hk (hs n (radial_deriv_tsupport (v n) h)))
      simp only [Set.indicator_of_notMem hk, weightedEnergyDensity, hz, hdz, zero_pow
        (by decide : 2 ≠ 0), mul_zero, add_zero, le_refl]
  · exact hQI
  · filter_upwards with r
    exact (((hdlim r).pow 2).const_mul (f r)).add
      (((hlim r).pow 2).const_mul (c ^ 2 * (f r)⁻¹))

/-- The smoothing is performed with actual compact bumps and produces
both limits needed for the Friedrichs form, under C1 regularity. -/
theorem radialMollify_weighted_limits (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (c : ℝ)
    (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u) (hcompact : HasCompactSupport u)
    {δ a b : ℝ} (hδ : 0 < δ) (ha : 0 < a - δ)
    (hs : tsupport u ⊆ Icc a b) :
    Tendsto (fun n => weightedStateVector f hf (radialMollify δ hδ n u)
      (radialMollify_smooth δ hδ n u hu.continuous).continuous) atTop
        (𝓝 (weightedStateVector f hf u hu.continuous)) ∧
      Tendsto (fun n => weightedEnergy f c (radialMollify δ hδ n u)) atTop
        (𝓝 (weightedEnergy f c u)) := by
  obtain ⟨U, hU⟩ := hu.continuous.bounded_above_of_compact_support hcompact
  obtain ⟨D, hD⟩ := (hu.continuous_deriv le_rfl).bounded_above_of_compact_support hcompact.deriv
  have hUa (r : ℝ) : |u r| ≤ U := by simpa only [Real.norm_eq_abs] using hU r
  have hDa (r : ℝ) : |deriv u r| ≤ D := by simpa only [Real.norm_eq_abs] using hD r
  constructor
  · exact weightedStateVector_tendsto_of_bounded f hf hpos u hu.continuous
      (fun n => radialMollify δ hδ n u)
      (fun n => (radialMollify_smooth δ hδ n u hu.continuous).continuous) hUa
      (fun n r => radialMollify_bound δ hδ n u hUa r)
      (radialMollify_tendsto δ hδ u hu.continuous)
  · exact weighted_energy_tendsto_on_compact f hf hpos c u
      (fun n => radialMollify δ hδ n u)
      (fun n => (radialMollify_smooth δ hδ n u hu.continuous).continuous)
      ha (fun n => radialMollify_tsupport δ hδ n u hs)
      (fun n r => radialMollify_bound δ hδ n u hUa r)
      (fun n r => radialMollify_deriv_bound δ hδ n u hu hcompact hDa r)
      (radialMollify_tendsto δ hδ u hu.continuous)
      (radialMollify_deriv_tendsto δ hδ u hu hcompact)

end UV.WeightedRadial

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted mollifier limits audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadial.weightedStateVector_coe,
    `UV.WeightedRadial.weightedStateVector_norm_sub_sq,
    `UV.WeightedRadial.weightedStateVector_tendsto_of_bounded,
    `UV.WeightedRadial.weighted_energy_tendsto_on_compact,
    `UV.WeightedRadial.radialMollify_weighted_limits]
  for name in roots do
    unless env.contains name do throwError "Missing weighted mollifier limits root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted mollifier limits axiom {dependency}"
  Lean.logInfo m!"Weighted mollifier limits roots passed: {roots.size}"
  Lean.logInfo m!"Weighted mollifier limits namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted mollifier limits transitive axioms: {state.axioms.toList}"
