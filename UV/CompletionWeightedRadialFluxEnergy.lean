import UV.CompletionPositiveInverseForm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Lean.Util.CollectAxioms

/-! Finite literal energy of the weighted Green modes.

The flux kernel is uniformly bounded even at the singular tip. A
bounded flux and a continuous Dirichlet state give a vanishing boundary
product. Positivity of the energy density then supplies integrability
directly from the fundamental theorem of calculus.
-/

noncomputable section
open MeasureTheory Set Real Filter
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology

namespace UV.WeightedRadial

theorem right_flux_product_bound {c x y : ℝ} (hc : 0 < c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y) :
    |(-c * (Real.exp (c * x) + Real.exp (-c * x))) * Real.exp (-c * y) / (2 * c)| ≤ 1 := by
  have hA : Real.exp (c * x) * Real.exp (-c * y) ≤ 1 := by
    rw [← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr hxy)]
  have hB : Real.exp (-c * x) * Real.exp (-c * y) ≤ 1 := by
    rw [← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonneg hc.le hx, mul_nonneg hc.le hy]
  have heq : (-c * (Real.exp (c * x) + Real.exp (-c * x))) *
      Real.exp (-c * y) / (2 * c) =
      -(Real.exp (c * x) * Real.exp (-c * y) +
        Real.exp (-c * x) * Real.exp (-c * y)) / 2 := by
    field_simp [hc.ne']
  rw [heq, abs_of_nonpos (show -(Real.exp (c*x)*Real.exp (-c*y) + Real.exp (-c*x)*Real.exp (-c*y))/2 ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))]
  linarith

theorem left_flux_product_bound {c x y : ℝ} (hc : 0 < c)
    (hy : 0 ≤ y) (hyx : y ≤ x) :
    |c * Real.exp (-c * x) * (Real.exp (c * y) - Real.exp (-c * y)) / (2 * c)| ≤ 1 := by
  have hA : Real.exp (-c * x) * Real.exp (c * y) ≤ 1 := by
    rw [← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr hyx)]
  have hB : 0 ≤ Real.exp (-c * x) * Real.exp (-c * y) := by positivity
  have hdiff : 0 ≤ Real.exp (c * y) - Real.exp (-c * y) := by
    apply sub_nonneg.mpr
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hc.le hy]
  have heq : c * Real.exp (-c * x) *
      (Real.exp (c * y) - Real.exp (-c * y)) / (2 * c) =
      (Real.exp (-c * x) * Real.exp (c * y) -
        Real.exp (-c * x) * Real.exp (-c * y)) / 2 := by
    field_simp [hc.ne']
  have hn : 0 ≤ c * Real.exp (-c * x) *
      (Real.exp (c * y) - Real.exp (-c * y)) / (2 * c) := by positivity
  rw [abs_of_nonneg hn, heq]
  linarith

/-- No inverse power of f occurs in this flux bound. -/
theorem originalGreenFlux_bound (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c : ℝ} (hc : 0 < c)
    (ρ : ℝ → ℝ) (hρ : Continuous ρ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    |originalGreenFlux f c ρ r| ≤ ∫ s in (0 : ℝ)..1, |ρ s| := by
  let L := fun s => rightFlux f c r / (2 * c) * (recessiveSolution f c s * ρ s)
  let R := fun s => leftFlux f c r / (2 * c) * (rightSolution f c s * ρ s)
  have hL : |∫ s in (0 : ℝ)..r, L s| ≤ ∫ s in (0 : ℝ)..r, |ρ s| := by
    apply intervalIntegral.norm_integral_le_of_norm_le (f := L) (g := fun s => |ρ s|) hr.1.le
      (ae_of_all _ fun s hs => ?_) (hρ.abs.intervalIntegrable _ _)
    have ht := right_flux_product_bound hc
      (profileClock_nonneg f hpos ⟨hr.1, hr.2.le⟩)
      (profileClock_nonneg f hpos ⟨hs.1, hs.2.trans hr.2.le⟩)
      (profileClock_antitone f hf hpos hs.1 hr.1 hs.2)
    have hfactor : |rightFlux f c r / (2 * c) * recessiveSolution f c s| ≤ 1 := by
      convert ht using 1
      simp only [rightFlux, recessiveSolution, if_pos hs.1, leftSolution]
      congr 1
      ring
    change |L s| ≤ |ρ s|
    dsimp only [L]
    rw [← mul_assoc, abs_mul]
    exact (mul_le_mul_of_nonneg_right hfactor (abs_nonneg _)).trans_eq (one_mul _)
  have hR : |∫ s in r..(1 : ℝ), R s| ≤ ∫ s in r..(1 : ℝ), |ρ s| := by
    apply intervalIntegral.norm_integral_le_of_norm_le (f := R) (g := fun s => |ρ s|) hr.2.le
      (ae_of_all _ fun s hs => ?_) (hρ.abs.intervalIntegrable _ _)
    have hs0 : 0 < s := hr.1.trans hs.1
    have ht := left_flux_product_bound hc
      (profileClock_nonneg f hpos ⟨hs0, hs.2⟩)
      (profileClock_antitone f hf hpos hr.1 hs0 hs.1.le)
    have hfactor : |leftFlux f c r / (2 * c) * rightSolution f c s| ≤ 1 := by
      convert ht using 1
      simp only [leftFlux, leftSolution, rightSolution]
      congr 1
      ring
    change |R s| ≤ |ρ s|
    dsimp only [R]
    rw [← mul_assoc, abs_mul]
    exact (mul_le_mul_of_nonneg_right hfactor (abs_nonneg _)).trans_eq (one_mul _)
  have heq : originalGreenFlux f c ρ r =
      (∫ s in (0 : ℝ)..r, L s) + ∫ s in r..(1 : ℝ), R s := by
    simp only [L, R, intervalIntegral.integral_const_mul, originalGreenFlux]
    ring
  rw [heq]
  calc
    _ ≤ |∫ s in (0 : ℝ)..r, L s| + |∫ s in r..(1 : ℝ), R s| := by
      simpa only [Real.norm_eq_abs] using norm_add_le (∫ s in (0 : ℝ)..r, L s) (∫ s in r..(1 : ℝ), R s)
    _ ≤ (∫ s in (0 : ℝ)..r, |ρ s|) + ∫ s in r..(1 : ℝ), |ρ s| := add_le_add hL hR
    _ = _ := intervalIntegral.integral_add_adjacent_intervals
      (hρ.abs.intervalIntegrable _ _) (hρ.abs.intervalIntegrable _ _)

theorem weighted_flux_product_continuous (ψ η : ℝ → ℝ) (hψ : Continuous ψ)
    (h0 : ψ 0 = 0) (h1 : ψ 1 = 0)
    (hη : ContinuousOn η (Ioo (0 : ℝ) 1)) {K : ℝ}
    (hbound : ∀ r ∈ Ioo (0 : ℝ) 1, |η r| ≤ K) :
    ContinuousOn (fun r => ψ r * η r) (Icc (0 : ℝ) 1) := by
  have hnorm (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : |ψ r * η r| ≤ |ψ r| * K := by
    by_cases hz : r = 0
    · simp [hz, h0]
    by_cases ho : r = 1
    · simp [ho, h1]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (hbound r ⟨lt_of_le_of_ne hr.1 (Ne.symm hz), lt_of_le_of_ne hr.2 ho⟩)
      (abs_nonneg _)
  have hend (a : ℝ) (ha : ψ a = 0) :
      ContinuousWithinAt (fun r => ψ r * η r) (Icc (0 : ℝ) 1) a := by
    change Tendsto _ _ (𝓝 (ψ a * η a))
    rw [ha, zero_mul]
    have hlim : Tendsto (fun r => |ψ r| * K) (𝓝[Icc (0 : ℝ) 1] a) (𝓝 0) := by
      simpa only [ha, norm_zero, zero_mul, Real.norm_eq_abs] using
        ((hψ.continuousWithinAt (s := Icc (0:ℝ) 1) (x := a)).norm.mul_const K)
    apply squeeze_zero_norm' _ hlim
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa only [Real.norm_eq_abs] using hnorm r hr
  intro r hr
  by_cases hz : r = 0
  · subst r
    exact hend 0 h0
  by_cases ho : r = 1
  · subst r
    exact hend 1 h1
  have hi : r ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hr.1 (Ne.symm hz), lt_of_le_of_ne hr.2 ho⟩
  exact (hψ.continuousAt.mul (hη.continuousAt (Ioo_mem_nhds hi.1 hi.2))).continuousWithinAt

/-- The energy integrability is a conclusion. Bounded flux and the
literal differential equations provide the vanishing endpoint term. -/
theorem weighted_flux_energy_identity (f ψ η ρ : ℝ → ℝ) (c : ℝ)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r)
    (hC : Continuous ψ) (h0 : ψ 0 = 0) (h1 : ψ 1 = 0) (hρ : Continuous ρ)
    (hψ : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ ((f r)⁻¹ * η r) r)
    (hη : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt η (c ^ 2 * (f r)⁻¹ * ψ r - ρ r) r)
    {K : ℝ} (hbound : ∀ r ∈ Ioo (0 : ℝ) 1, |η r| ≤ K) :
    Integrable (weightedEnergyDensity f c ψ) radialMeasure ∧
      weightedEnergy f c ψ = ∫ r, ψ r * ρ r ∂radialMeasure := by
  let P := fun x => ∫ r in (0 : ℝ)..x, ψ r * ρ r
  let F := fun x => ψ x * η x + P x
  have hq := hC.mul hρ
  have hP (r : ℝ) : HasDerivAt P (ψ r * ρ r) r :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
      hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun r => (hP r).continuousAt
  have hF : ContinuousOn F (Icc (0 : ℝ) 1) :=
    (weighted_flux_product_continuous ψ η hC h0 h1
      (fun r hr => (hη r hr).continuousAt.continuousWithinAt) hbound).add hPc.continuousOn
  have hFd (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt F (weightedEnergyDensity f c ψ r) r := by
    convert ((hψ r hr).mul (hη r hr)).add (hP r) using 1
    rw [weightedEnergyDensity, (hψ r hr).deriv]
    field_simp [(hpos r hr).ne']
    ring
  have hInt : IntegrableOn (weightedEnergyDensity f c ψ) (Ioc (0 : ℝ) 1) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hF hFd
      (fun r hr => weightedEnergyDensity_nonneg f c ψ (hpos r hr).le)
  refine ⟨hInt, ?_⟩
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (0 : ℝ) ≤ 1 by norm_num) hF hFd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hInt)
  simp only [F, h0, h1, zero_mul, zero_add, P, intervalIntegral.integral_same, sub_zero]
    at hFTC
  simpa only [weightedEnergy, radialMeasure, intervalIntegral.integral_of_le zero_le_one]
    using hFTC

end UV.WeightedRadial

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted flux energy audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadial.right_flux_product_bound,
    `UV.WeightedRadial.left_flux_product_bound,
    `UV.WeightedRadial.originalGreenFlux_bound,
    `UV.WeightedRadial.weighted_flux_product_continuous,
    `UV.WeightedRadial.weighted_flux_energy_identity]
  for name in roots do
    unless env.contains name do throwError "Missing weighted flux energy root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted flux energy axiom {dependency}"
  Lean.logInfo m!"Weighted flux energy roots passed: {roots.size}"
  Lean.logInfo m!"Weighted flux energy namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted flux energy transitive axioms: {state.axioms.toList}"
