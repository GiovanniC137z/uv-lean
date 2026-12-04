import UV.CompletionWeightedRadialGround
import Lean.Util.CollectAxioms

/-! The literal weighted Dirichlet energy on the original test core.

The equality with the actual self-adjoint inverse is obtained by
integration of the flux identity. This provides the source energy,
with its original f(r)dr norm and exact coefficients.
-/

noncomputable section
open MeasureTheory Set Real Filter
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.ExpandedRadialOperator (radialTests)
open scoped ContDiff Topology InnerProductSpace

namespace UV.WeightedRadial

def weightedEnergyDensity (f : ℝ → ℝ) (c : ℝ) (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  f r * (deriv ψ r) ^ 2 + c ^ 2 * (f r)⁻¹ * (ψ r) ^ 2

def weightedEnergy (f : ℝ → ℝ) (c : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  ∫ r, weightedEnergyDensity f c ψ r ∂radialMeasure

theorem weightedEnergyDensity_nonneg (f : ℝ → ℝ) (c : ℝ) (ψ : ℝ → ℝ)
    {r : ℝ} (hr : 0 ≤ f r) : 0 ≤ weightedEnergyDensity f c ψ r := by
  unfold weightedEnergyDensity
  positivity

theorem weightedEnergyDensity_test_continuous (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r) (c : ℝ) (ψ : radialTests) :
    Continuous (weightedEnergyDensity f c ψ) := by
  have hd := ψ.property.1.continuous_deriv (by simp)
  have hp : Continuous (fun r => c ^ 2 * (f r)⁻¹ * (ψ r) ^ 2) :=
    interior_multiplier_continuous _ _
      (continuousOn_const.mul (hf.continuousOn.inv₀ fun r hr => (hpos r hr).ne'))
      (ψ.property.1.continuous.pow 2)
      (by
        have hs : tsupport (fun r => (ψ r) ^ 2) ⊆ tsupport (ψ : ℝ → ℝ) := by
          simp only [pow_two]
          exact tsupport_mul_subset_left
        exact hs.trans ψ.property.2)
  exact (hf.mul (hd.pow 2)).add hp

theorem weightedEnergyDensity_tsupport (f : ℝ → ℝ) (c : ℝ) (ψ : ℝ → ℝ) :
    tsupport (weightedEnergyDensity f c ψ) ⊆ tsupport ψ := by
  apply closure_minimal _ (isClosed_tsupport ψ)
  intro r hr
  by_contra hs
  have hψ := image_eq_zero_of_notMem_tsupport hs
  have hd : deriv ψ r = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hs (radial_deriv_tsupport ψ h))
  exact hr (by simp [weightedEnergyDensity, hψ, hd])

theorem radial_integral_eq_interval_of_tsupport (g : ℝ → ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : b < 1) (hab : a ≤ b)
    (hs : tsupport g ⊆ Ioo a b) :
    (∫ r, g r ∂radialMeasure) = ∫ r in a..b, g r := by
  rw [intervalIntegral.integral_of_le hab]
  change (∫ r in Ioc (0 : ℝ) 1, g r) = _
  apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc
    (fun r hr => ⟨ha.trans hr.1, hr.2.trans hb.le⟩)
  intro r hr
  exact image_eq_zero_of_notMem_tsupport (fun h => hr.2 ⟨(hs h).1, (hs h).2.le⟩)

theorem weightedTest_energy_identity (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r) (c : ℝ) (ψ : radialTests) :
    (∫ r, weightedTestDensity f c ψ r * ψ r ∂radialMeasure) = weightedEnergy f c ψ := by
  obtain ⟨a, b, ha, hb, hr, hs⟩ := radialTest_interval_enclosure ψ
    (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 :=
    fun _ hx => ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  have hE := weightedEnergyDensity_test_continuous f hf hpos c ψ
  have hD := (weightedTestDensity_continuous f hf hf1 hpos c ψ).mul ψ.property.1.continuous
  have hd : ∀ r ∈ uIcc a b, HasDerivAt (fun x => ψ x * weightedTestFlux f ψ x)
      (weightedEnergyDensity f c ψ r - weightedTestDensity f c ψ r * ψ r) r := by
    intro r hr'
    rw [uIcc_of_le (hr.1.trans hr.2)] at hr'
    have hψ := (ψ.property.1.differentiable (by simp)).differentiableAt.hasDerivAt (x := r)
    convert hψ.mul (weightedTest_flux_equation f hf1 c ψ (hsub hr')) using 1
    dsimp only [weightedEnergyDensity, weightedTestFlux]
    ring
  have hψa : ψ a = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl a) (hs h).1)
  have hψb : ψ b = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl b) (hs h).2)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hE.sub hD).intervalIntegrable a b)
  simp only [hψa, hψb, zero_mul, sub_self] at hFTC
  rw [intervalIntegral.integral_sub (hE.intervalIntegrable a b) (hD.intervalIntegrable a b)] at hFTC
  have hforceSupport : tsupport (fun r => weightedTestDensity f c ψ r * ψ r) ⊆ Ioo a b :=
    tsupport_mul_subset_right.trans hs
  rw [weightedEnergy, radial_integral_eq_interval_of_tsupport _ ha hb (hr.1.trans hr.2)
      hforceSupport,
    radial_integral_eq_interval_of_tsupport _ ha hb (hr.1.trans hr.2)
      ((weightedEnergyDensity_tsupport f c ψ).trans hs)]
  exact (sub_eq_zero.mp hFTC).symm

theorem weightedForcingVector_test_inner (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (c : ℝ) (ψ : radialTests) :
    ⟪weightedForcingVector f hf hf1 hpos c ψ, weightedTestEmbedding f hf ψ⟫_ℝ =
      weightedEnergy f c ψ := by
  rw [← weightedTest_energy_identity f hf hf1 (fun r hr => hpos r hr.1) c ψ, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [weightedForcingVector_coe f hf hf1 hpos c ψ,
    weightedTestEmbedding_coe f hf ψ, ae_restrict_mem measurableSet_Ioc] with r hq hψ hr
  rw [hq, hψ]
  change (sqrt (f r) * ψ r) * (weightedTestDensity f c ψ r / sqrt (f r)) = _
  field_simp [(Real.sqrt_pos.mpr (hpos r hr.1)).ne']

theorem weightedRadialOperator_test_energy (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B) (ψ : radialTests) :
    ⟪weightedRadialOperator f hf hf1 hpos hc hB hbound
      ⟨weightedTestEmbedding f hf ψ,
        weightedRadialOperator_test_mem f hf hf1 hpos hc hB hbound ψ⟩,
        weightedTestEmbedding f hf ψ⟫_ℝ = weightedEnergy f c ψ := by
  rw [weightedRadialOperator_on_test f hf hf1 hpos hc hB hbound ψ]
  exact weightedForcingVector_test_inner f hf hf1 hpos c ψ

end UV.WeightedRadial

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted radial energy audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadial.weightedEnergyDensity_nonneg,
    `UV.WeightedRadial.weightedEnergyDensity_test_continuous,
    `UV.WeightedRadial.weightedEnergyDensity_tsupport,
    `UV.WeightedRadial.radial_integral_eq_interval_of_tsupport,
    `UV.WeightedRadial.weightedTest_energy_identity,
    `UV.WeightedRadial.weightedForcingVector_test_inner,
    `UV.WeightedRadial.weightedRadialOperator_test_energy]
  for name in roots do
    unless env.contains name do throwError "Missing weighted radial energy root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted radial energy axiom {dependency}"
  Lean.logInfo m!"Weighted radial energy roots passed: {roots.size}"
  Lean.logInfo m!"Weighted radial energy namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted radial energy transitive axioms: {state.axioms.toList}"
