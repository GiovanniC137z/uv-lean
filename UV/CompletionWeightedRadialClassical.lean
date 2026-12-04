import UV.CompletionWeightedRadialSmoothing
import Lean.Util.CollectAxioms

/-! Classical flux equations for the actual variable-profile Green modes.

The original weighted-space response solves -(f psi')'+c² psi/f=rho.
The force is identified from the literal integral kernel, including
the L2 eigenmode's two square-root factors. No eigenfunction ODE is
introduced as a separate premise.
-/

noncomputable section
open MeasureTheory Set Real Filter
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology

namespace UV.WeightedRadial

def originalGreenApplied (f : ℝ → ℝ) (c : ℝ) (ρ : ℝ → ℝ) (r : ℝ) : ℝ :=
  (rightSolution f c r * (∫ s in (0 : ℝ)..r, recessiveSolution f c s * ρ s) +
    leftSolution f c r * (∫ s in r..(1 : ℝ), rightSolution f c s * ρ s)) / (2 * c)

def originalGreenFlux (f : ℝ → ℝ) (c : ℝ) (ρ : ℝ → ℝ) (r : ℝ) : ℝ :=
  (rightFlux f c r * (∫ s in (0 : ℝ)..r, recessiveSolution f c s * ρ s) +
    leftFlux f c r * (∫ s in r..(1 : ℝ), rightSolution f c s * ρ s)) / (2 * c)

theorem originalGreen_solves (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c : ℝ} (hc : 0 < c)
    (hTip : Tendsto (profileClock f) (𝓝[>] (0 : ℝ)) atTop)
    (ρ : ℝ → ℝ) (hρ : Continuous ρ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (originalGreenApplied f c ρ) ((f r)⁻¹ * originalGreenFlux f c ρ r) r ∧
      HasDerivAt (originalGreenFlux f c ρ)
        (c ^ 2 * (f r)⁻¹ * originalGreenApplied f c ρ r - ρ r) r := by
  let U := fun x => ∫ s in (0 : ℝ)..x, recessiveSolution f c s * ρ s
  let V := fun x => ∫ s in x..(1 : ℝ), rightSolution f c s * ρ s
  have hL := (recessiveSolution_continuous f hf hpos hc hTip).mul hρ
  have hR : ContinuousOn (fun s => rightSolution f c s * ρ s) (Ioi 0) :=
    fun s hs => ((rightSolution_hasDerivAt f hf hpos c hs).continuousAt.mul
      hρ.continuousAt).continuousWithinAt
  have hU : HasDerivAt U (leftSolution f c r * ρ r) r := by
    have h : HasDerivAt U (recessiveSolution f c r * ρ r) r :=
      intervalIntegral.integral_hasDerivAt_right (hL.intervalIntegrable 0 r)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hL.continuousOn r hr.1)
        hL.continuousAt
    simpa only [recessiveSolution, if_pos hr.1] using h
  have hV : HasDerivAt V (-(rightSolution f c r * ρ r)) r := by
    apply intervalIntegral.integral_hasDerivAt_left
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.2.le]
      exact hR.mono fun _ hs => hr.1.trans_le hs.1
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hR r hr.1
    · exact (rightSolution_hasDerivAt f hf hpos c hr.1).continuousAt.mul hρ.continuousAt
  constructor
  · convert (((rightSolution_hasDerivAt f hf hpos c hr.1).mul hU).add
      ((leftSolution_hasDerivAt f hf hpos c hr.1).mul hV)).div_const (2 * c) using 1
    dsimp only [originalGreenApplied, originalGreenFlux, U, V]
    ring
  · convert (((rightFlux_hasDerivAt f hf hpos c hr.1).mul hU).add
      ((leftFlux_hasDerivAt f hf hpos c hr.1).mul hV)).div_const (2 * c) using 1
    dsimp only [originalGreenApplied, originalGreenFlux, U, V]
    generalize (f r)⁻¹ = a
    field_simp [hc.ne']
    linear_combination (ρ r) * (fundamental_wronskian f c r)

theorem originalGreenApplied_eq_integral (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c : ℝ} (hc : 0 < c)
    (hTip : Tendsto (profileClock f) (𝓝[>] (0 : ℝ)) atTop)
    (ρ : ℝ → ℝ) (hρ : Continuous ρ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    originalGreenApplied f c ρ r = ∫ s, originalGreen f c r s * ρ s ∂radialMeasure := by
  let L := fun s => rightSolution f c r / (2 * c) * (recessiveSolution f c s * ρ s)
  let R := fun s => leftSolution f c r / (2 * c) * (rightSolution f c s * ρ s)
  have hleft (s : ℝ) (hs : s ∈ uIcc 0 r) : originalGreen f c r s * ρ s = L s := by
    rw [uIcc_of_le hr.1.le] at hs
    by_cases h0 : s = 0
    · subst s
      simp [originalGreen, L, recessiveSolution]
    · have hsp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h0)
      rw [originalGreen_eq_fundamental f hf hpos c ⟨hr.1, hr.2.le⟩
        ⟨hsp, hs.2.trans hr.2.le⟩, min_eq_right hs.2, max_eq_left hs.2]
      dsimp only [L]
      ring
  have hright (s : ℝ) (hs : s ∈ uIcc r 1) : originalGreen f c r s * ρ s = R s := by
    rw [uIcc_of_le hr.2.le] at hs
    rw [originalGreen_eq_fundamental f hf hpos c ⟨hr.1, hr.2.le⟩
      ⟨hr.1.trans_le hs.1, hs.2⟩, min_eq_left hs.1, max_eq_right hs.1,
      recessiveSolution, if_pos hr.1]
    dsimp only [R]
    ring
  have hLi : IntervalIntegrable (fun s => originalGreen f c r s * ρ s) volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.congr (f := L) _ hleft
    exact (continuous_const.mul
      ((recessiveSolution_continuous f hf hpos hc hTip).mul hρ)).continuousOn
  have hRi : IntervalIntegrable (fun s => originalGreen f c r s * ρ s) volume r 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.congr (f := R) _ hright
    rw [uIcc_of_le hr.2.le]
    have hR : ContinuousOn (rightSolution f c) (Icc r 1) :=
      fun _ hs => (rightSolution_hasDerivAt f hf hpos c (hr.1.trans_le hs.1)).continuousAt.continuousWithinAt
    exact continuousOn_const.mul (hR.mul hρ.continuousOn)
  change _ = ∫ s in Ioc (0 : ℝ) 1, _
  rw [← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals hLi hRi,
    intervalIntegral.integral_congr hleft, intervalIntegral.integral_congr hright]
  dsimp only [L, R, originalGreenApplied]
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem originalGreenResponse_at_continuous (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c : ℝ} (hc : 0 < c)
    (hTip : Tendsto (profileClock f) (𝓝[>] (0 : ℝ)) atTop)
    (u : RealRadialL2) (ρ : ℝ → ℝ) (hρ : Continuous ρ)
    (hu : ∀ᵐ s ∂radialMeasure, sqrt (f s) * u s = ρ s)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    originalGreenResponse f c u r = originalGreenApplied f c ρ r := by
  rw [originalGreenApplied_eq_integral f hf hpos hc hTip ρ hρ hr]
  apply integral_congr_ae
  filter_upwards [hu] with s hs
  rw [hs]

theorem weightedGreen_classical_eigenmode (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B e : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B)
    (hTip : Tendsto (profileClock f) (𝓝[>] (0 : ℝ)) atTop)
    (he : e ≠ 0) (u : RealRadialL2)
    (hEig : weightedGreenOperator f hf hpos hc hB hbound u = e • u) :
    ∃ ψ η : ℝ → ℝ, Continuous ψ ∧ ψ 0 = 0 ∧ ψ 1 = 0 ∧
      (∀ᵐ r ∂radialMeasure, u r = sqrt (f r) * ψ r) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ ((f r)⁻¹ * η r) r) ∧
      ∀ r ∈ Ioo (0 : ℝ) 1,
        HasDerivAt η ((c ^ 2 * (f r)⁻¹ - e⁻¹ * f r) * ψ r) r := by
  obtain ⟨ψ, hC, h0, h1, hu, hψ⟩ :=
    weightedGreen_eigenmode_representative f hf hpos hc hB hbound hTip he u hEig
  let ρ := fun r => f r * ψ r
  let η := fun r => originalGreenFlux f c ρ r / e
  have hρ : Continuous ρ := hf.mul hC
  have hforce : ∀ᵐ r ∂radialMeasure, sqrt (f r) * u r = ρ r := by
    filter_upwards [hu, ae_restrict_mem measurableSet_Ioc] with r hr hs
    rw [hr, ← mul_assoc, Real.mul_self_sqrt (hpos r hs.1).le]
  have hR (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      originalGreenResponse f c u r = originalGreenApplied f c ρ r :=
    originalGreenResponse_at_continuous f hf hpos hc hTip u ρ hρ hforce hr
  refine ⟨ψ, η, hC, h0, h1, hu, ?_, ?_⟩
  · intro r hr
    have hd := ((originalGreen_solves f hf hpos hc hTip ρ hρ hr).1).div_const e
    have hval : (f r)⁻¹ * η r = ((f r)⁻¹ * originalGreenFlux f c ρ r) / e := by
      dsimp only [η]
      ring
    rw [hval]
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    rw [hψ x, hR x hx]
  · intro r hr
    have hd := ((originalGreen_solves f hf hpos hc hTip ρ hρ hr).2).div_const e
    convert hd using 1
    rw [← hR r hr]
    dsimp only [ρ]
    rw [hψ r]
    ring

end UV.WeightedRadial

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted radial classical audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadial.originalGreen_solves,
    `UV.WeightedRadial.originalGreenApplied_eq_integral,
    `UV.WeightedRadial.originalGreenResponse_at_continuous,
    `UV.WeightedRadial.weightedGreen_classical_eigenmode]
  for name in roots do
    unless env.contains name do throwError "Missing weighted radial classical root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted radial classical axiom {dependency}"
  Lean.logInfo m!"Weighted radial classical roots passed: {roots.size}"
  Lean.logInfo m!"Weighted radial classical namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted radial classical transitive axioms: {state.axioms.toList}"
