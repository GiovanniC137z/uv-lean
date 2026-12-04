import UV.CompletionWeightedRadialFluxEnergy
import Lean.Util.CollectAxioms

/-! The literal finite energy of each actual weighted Green eigenmode.
The normalized weighted norm, the original flux, and its boundary
control are retained together for the following core approximation.
-/

noncomputable section
open MeasureTheory Set Real Filter
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology InnerProductSpace

namespace UV.WeightedRadial

theorem weighted_representative_norm_sq (f ψ : ℝ → ℝ)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (u : RealRadialL2)
    (hu : ∀ᵐ r ∂radialMeasure, u r = sqrt (f r) * ψ r) :
    ‖u‖ ^ 2 = ∫ r, f r * (ψ r) ^ 2 ∂radialMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, ae_restrict_mem measurableSet_Ioc] with r hr hs
  rw [hr]
  change (sqrt (f r) * ψ r) * (sqrt (f r) * ψ r) = _
  calc
    _ = (sqrt (f r)) ^ 2 * (ψ r) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt (hpos r hs.1).le]

theorem weightedGreen_eigenmode_energy_data (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B e : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B)
    (hTip : Tendsto (profileClock f) (𝓝[>] (0 : ℝ)) atTop)
    (he : e ≠ 0) (u : RealRadialL2)
    (hEig : weightedGreenOperator f hf hpos hc hB hbound u = e • u) :
    ∃ ψ η : ℝ → ℝ, ∃ K : ℝ,
      Continuous ψ ∧ ψ 0 = 0 ∧ ψ 1 = 0 ∧
      (∀ᵐ r ∂radialMeasure, u r = sqrt (f r) * ψ r) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ ((f r)⁻¹ * η r) r) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        HasDerivAt η ((c ^ 2 * (f r)⁻¹ - e⁻¹ * f r) * ψ r) r) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, |η r| ≤ K) ∧
      Integrable (weightedEnergyDensity f c ψ) radialMeasure ∧
      weightedEnergy f c ψ = e⁻¹ * ‖u‖ ^ 2 := by
  obtain ⟨ψ, hC, h0, h1, hRep, hψ⟩ :=
    weightedGreen_eigenmode_representative f hf hpos hc hB hbound hTip he u hEig
  let ρ := fun r => f r * ψ r
  let σ := fun r => e⁻¹ * ρ r
  let η := fun r => originalGreenFlux f c ρ r / e
  let K := (∫ s in (0 : ℝ)..1, |ρ s|) / |e|
  have hρ : Continuous ρ := hf.mul hC
  have hσ : Continuous σ := continuous_const.mul hρ
  have hforce : ∀ᵐ r ∂radialMeasure, sqrt (f r) * u r = ρ r := by
    filter_upwards [hRep, ae_restrict_mem measurableSet_Ioc] with r hr hs
    rw [hr, ← mul_assoc, Real.mul_self_sqrt (hpos r hs.1).le]
  have hR (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      originalGreenResponse f c u r = originalGreenApplied f c ρ r :=
    originalGreenResponse_at_continuous f hf hpos hc hTip u ρ hρ hforce hr
  have hApplied (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      originalGreenApplied f c ρ r = e * ψ r := by
    rw [hψ r, hR r hr]
    field_simp [he]
  have hDψ (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt ψ ((f r)⁻¹ * η r) r := by
    have hd := ((originalGreen_solves f hf hpos hc hTip ρ hρ hr).1).div_const e
    have hval : (f r)⁻¹ * η r = ((f r)⁻¹ * originalGreenFlux f c ρ r) / e := by
      dsimp only [η]
      ring
    rw [hval]
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    rw [hψ x, hR x hx]
  have hDη (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt η (c ^ 2 * (f r)⁻¹ * ψ r - σ r) r := by
    convert ((originalGreen_solves f hf hpos hc hTip ρ hρ hr).2).div_const e using 1
    rw [hApplied r hr]
    dsimp only [σ]
    field_simp [he]
  have hFlux (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : |η r| ≤ K := by
    dsimp only [η, K]
    rw [abs_div]
    exact div_le_div_of_nonneg_right (originalGreenFlux_bound f hf hpos hc ρ hρ hr)
      (abs_nonneg e)
  have hEnergy := weighted_flux_energy_identity f ψ η σ c
    (fun r hr => hpos r hr.1) hC h0 h1 hσ hDψ hDη hFlux
  refine ⟨ψ, η, K, hC, h0, h1, hRep, hDψ, ?_, hFlux, hEnergy.1, ?_⟩
  · intro r hr
    convert hDη r hr using 1
    dsimp only [σ, ρ]
    ring
  · rw [hEnergy.2, weighted_representative_norm_sq f ψ hpos u hRep,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with r
    dsimp only [σ, ρ]
    ring

end UV.WeightedRadial

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted mode energy audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadial.weighted_representative_norm_sq,
    `UV.WeightedRadial.weightedGreen_eigenmode_energy_data]
  for name in roots do
    unless env.contains name do throwError "Missing weighted mode energy root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted mode energy axiom {dependency}"
  Lean.logInfo m!"Weighted mode energy roots passed: {roots.size}"
  Lean.logInfo m!"Weighted mode energy namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted mode energy transitive axioms: {state.axioms.toList}"
