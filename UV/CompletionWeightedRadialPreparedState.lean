import UV.CompletionWeightedRadialSource
import Lean.Util.CollectAxioms

/-! An actual normalized charged ground state in the source radial measure.
The record below is populated by the constructed Friedrichs operator;
none of its analytic fields is assumed by the existence theorem.
-/

noncomputable section
open MeasureTheory Set Real Filter
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.WeightedRadial
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.ExpandedRadialOperator (radialTests)
open scoped Topology ContDiff InnerProductSpace

namespace UV.WeightedRadialSource

structure RadialGroundState (f : ℝ → ℝ) (c : ℝ) where
  energy : ℝ
  energy_positive : 0 < energy
  state : ℝ → ℝ
  flux : ℝ → ℝ
  fluxBound : ℝ
  fluxBound_nonnegative : 0 ≤ fluxBound
  state_continuous : Continuous state
  state_zero : state 0 = 0
  state_one : state 1 = 0
  normalized : (∫ r, f r * (state r) ^ 2 ∂radialMeasure) = 1
  state_derivative : ∀ r ∈ Ioo (0 : ℝ) 1,
    HasDerivAt state ((f r)⁻¹ * flux r) r
  flux_derivative : ∀ r ∈ Ioo (0 : ℝ) 1,
    HasDerivAt flux ((c ^ 2 * (f r)⁻¹ - energy * f r) * state r) r
  flux_bound : ∀ r ∈ Ioo (0 : ℝ) 1, |flux r| ≤ fluxBound
  energy_integrable : Integrable (weightedEnergyDensity f c state) radialMeasure
  energy_identity : weightedEnergy f c state = energy
  lowest_on_tests : ∀ ψ : radialTests,
    energy * (∫ r, f r * (ψ r) ^ 2 ∂radialMeasure) ≤ weightedEnergy f c ψ

theorem source_ground_state_exists {f g : ℝ → ℝ}
    (D : SourceFiniteCurvatureProfile f g) (c : ℝ) (hc : 0 < c) :
    Nonempty (RadialGroundState f c) := by
  obtain ⟨E, hE, u, hu, hHu, hLowest⟩ := (source_operator_ground_state D) c hc
  have hGInv : (green D) c hc ((radialOperator D) c hc u) = (u : RealRadialL2) :=
    UV.ExpandedRadialOperator.green_inverse ((green D) c hc)
      (weightedGreenOperator_injective _ (extension_continuous D) (extension_C1_interior D)
        (extension_positive D) hc (action_positive D).le (extension_action_bound D)) u
  rw [hHu, map_smul] at hGInv
  have hGE : (green D) c hc (u : RealRadialL2) = E⁻¹ • (u : RealRadialL2) := by
    calc
      _ = (E⁻¹ * E) • (green D) c hc (u : RealRadialL2) := by
        rw [inv_mul_cancel₀ hE.ne', one_smul]
      _ = E⁻¹ • (E • (green D) c hc (u : RealRadialL2)) := by rw [smul_smul]
      _ = _ := by rw [hGInv]
  obtain ⟨ψ, η, K, hC, h0, h1, hRep, hDψ, hDη, hFlux, hInt, hEnergy⟩ :=
    weightedGreen_eigenmode_energy_data _ (extension_continuous D) (extension_positive D) hc
      (action_positive D).le (extension_action_bound D) (extension_clock_tip D)
      (inv_ne_zero hE.ne') (u : RealRadialL2) hGE
  have hK : 0 ≤ K := (abs_nonneg (η (1 / 2))).trans (hFlux (1 / 2) (by norm_num))
  have hnorm : (∫ r, f r * (ψ r) ^ 2 ∂radialMeasure) = 1 := by
    have h := weighted_representative_norm_sq _ ψ (extension_positive D) (u : RealRadialL2) hRep
    rw [hu, one_pow] at h
    calc
      _ = ∫ r, profileExtension f r * (ψ r) ^ 2 ∂radialMeasure := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [profileExtension_eq f ⟨hr.1.le, hr.2⟩]
      _ = 1 := h.symm
  have hEI : Integrable (weightedEnergyDensity f c ψ) radialMeasure := by
    apply hInt.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simp only [weightedEnergyDensity, profileExtension_eq f ⟨hr.1.le, hr.2⟩]
  have hEeq : weightedEnergy f c ψ = E := by
    rw [← extension_energy_preserved f c ψ, hEnergy, inv_inv, hu, one_pow, mul_one]
  refine ⟨{
    energy := E
    energy_positive := hE
    state := ψ
    flux := η
    fluxBound := K
    fluxBound_nonnegative := hK
    state_continuous := hC
    state_zero := h0
    state_one := h1
    normalized := hnorm
    state_derivative := ?_
    flux_derivative := ?_
    flux_bound := hFlux
    energy_integrable := hEI
    energy_identity := hEeq
    lowest_on_tests := ?_ }⟩
  · intro r hr
    simpa only [profileExtension_eq f ⟨hr.1.le, hr.2.le⟩] using hDψ r hr
  · intro r hr
    simpa only [profileExtension_eq f ⟨hr.1.le, hr.2.le⟩, inv_inv] using hDη r hr
  · intro θ
    let v : ((radialOperator D) c hc).domain :=
      ⟨weightedTestEmbedding (profileExtension f) (extension_continuous D) θ,
        weightedRadialOperator_test_mem _ (extension_continuous D) (extension_C1_interior D)
          (extension_positive D) hc (action_positive D).le (extension_action_bound D) θ⟩
    calc
      E * (∫ r, f r * (θ r) ^ 2 ∂radialMeasure) = E * ‖(v : RealRadialL2)‖ ^ 2 := by
        dsimp only [v]
        rw [test_embedding_eq_weightedStateVector, (extension_norm_preserved D)]
      _ ≤ ⟪(radialOperator D) c hc v, (v : RealRadialL2)⟫_ℝ := hLowest v
      _ = weightedEnergy (profileExtension f) c θ :=
        weightedRadialOperator_test_energy _ (extension_continuous D) (extension_C1_interior D)
          (extension_positive D) hc (action_positive D).le (extension_action_bound D) θ
      _ = weightedEnergy f c θ := extension_energy_preserved f c θ

end UV.WeightedRadialSource

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Prepared weighted ground state audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[`UV.WeightedRadialSource.source_ground_state_exists]
  for name in roots do
    unless env.contains name do throwError "Missing prepared weighted ground state root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved prepared weighted ground state axiom {dependency}"
  Lean.logInfo m!"Prepared weighted ground state roots passed: {roots.size}"
  Lean.logInfo m!"Prepared weighted ground state namespace audit passed: {names.length}"
  Lean.logInfo m!"Prepared weighted ground state transitive axioms: {state.axioms.toList}"
