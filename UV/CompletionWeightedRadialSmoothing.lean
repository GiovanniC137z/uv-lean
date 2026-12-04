import UV.CompletionWeightedRadialInverse
import UV.CompletionWeightedRadialTip
import Mathlib.Topology.Order.LeftRight
import Lean.Util.CollectAxioms

/-! Continuous original-measure Green responses at the singular tip.

The original radial response, before multiplication by sqrt(f), has
both Dirichlet limits when the actual profile clock tends to infinity.
The tip condition is stated explicitly here and is supplied by the
quantitative profile-clock theorem for the finite-action source class.
-/

noncomputable section
open MeasureTheory Set Real Filter
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology

namespace UV.WeightedRadial

def recessiveSolution (f : ℝ → ℝ) (c r : ℝ) : ℝ :=
  if 0 < r then leftSolution f c r else 0

theorem recessiveSolution_continuous (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c : ℝ} (hc : 0 < c)
    (hTip : Tendsto (profileClock f) (𝓝[>] (0 : ℝ)) atTop) :
    Continuous (recessiveSolution f c) := by
  have ht : Tendsto (leftSolution f c) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [leftSolution, Function.comp_def] using
      Real.tendsto_exp_atBot.comp (hTip.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  apply continuous_iff_continuousAt.mpr
  intro r
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hr] with s hs
    simp [recessiveSolution, not_lt.mpr (show s < 0 from hs).le]
  · apply continuousAt_iff_continuous_left'_right'.mpr
    constructor
    · change Tendsto (recessiveSolution f c) (𝓝[<] (0 : ℝ))
        (𝓝 (recessiveSolution f c 0))
      simp only [recessiveSolution, lt_self_iff_false, if_false]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (if_neg (not_lt.mpr (show r < 0 from hr).le) : (if 0 < r then leftSolution f c r else 0) = 0).symm
    · change Tendsto (recessiveSolution f c) (𝓝[>] (0 : ℝ))
        (𝓝 (recessiveSolution f c 0))
      simp only [recessiveSolution, lt_self_iff_false, if_false]
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (if_pos hr).symm
  · apply (leftSolution_hasDerivAt f hf hpos c hr).continuousAt.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with s hs
    simp only [recessiveSolution, if_pos (show 0 < s from hs)]

def originalGreen (f : ℝ → ℝ) (c r s : ℝ) : ℝ :=
  if r ∈ Ioc (0 : ℝ) 1 ∧ s ∈ Ioc (0 : ℝ) 1 then
    dirichletImageGreen c (profileClock f r) (profileClock f s) else 0

theorem originalGreen_measurable (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (c : ℝ) :
    Measurable (fun p : ℝ × ℝ => originalGreen f c p.1 p.2) := by
  have h := (dirichletImageGreen_continuous c).measurable.comp
    (((profileClock_measurable f hf hpos).comp measurable_fst).prodMk
      ((profileClock_measurable f hf hpos).comp measurable_snd))
  exact h.ite (measurableSet_Ioc.prod measurableSet_Ioc) measurable_const

theorem originalGreen_eq_fundamental (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (c : ℝ) {r s : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1) :
    originalGreen f c r s =
      recessiveSolution f c (min r s) * rightSolution f c (max r s) / (2 * c) := by
  rw [originalGreen, if_pos ⟨hr, hs⟩, recessiveSolution,
    if_pos (lt_min hr.1 hs.1)]
  rcases le_total r s with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact imageGreen_eq_fundamental_product f hf hpos c hr.1 hs.1 h
  · rw [min_eq_right h, max_eq_left h, dirichletImageGreen_symmetric]
    exact imageGreen_eq_fundamental_product f hf hpos c hs.1 hr.1 h

theorem originalGreen_continuous (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c : ℝ} (hc : 0 < c)
    (hTip : Tendsto (profileClock f) (𝓝[>] (0 : ℝ)) atTop) (s : ℝ) :
    Continuous (fun r => originalGreen f c r s) := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · let q := fun r : ℝ => max 0 (min r 1)
    have hq : Continuous q := continuous_const.max (continuous_id.min continuous_const)
    have hmin : Continuous (fun r => recessiveSolution f c (min (q r) s)) :=
      (recessiveSolution_continuous f hf hpos hc hTip).comp (hq.min continuous_const)
    have hmax : Continuous (fun r => rightSolution f c (max (q r) s)) := by
      apply continuous_iff_continuousAt.mpr
      intro r
      have hx : 0 < max (q r) s := hs.1.trans_le (le_max_right _ _)
      have hcmax : Continuous (fun u : ℝ => max (q u) s) := hq.max continuous_const
      exact (rightSolution_hasDerivAt f hf hpos c
        hx).continuousAt.comp (f := fun u : ℝ => max (q u) s) (x := r) hcmax.continuousAt
    have H := (hmin.mul hmax).div_const (2 * c)
    apply H.congr
    intro r
    symm
    change originalGreen f c r s = recessiveSolution f c (min (q r) s) * rightSolution f c (max (q r) s) / (2 * c)
    by_cases h₀ : 0 < r
    · by_cases h₁ : r ≤ 1
      · have hqr : q r = r := by simp [q, min_eq_left h₁, max_eq_right h₀.le]
        rw [hqr]
        exact originalGreen_eq_fundamental f hf hpos c ⟨h₀, h₁⟩ hs
      · have hq₁ : q r = 1 := by simp [q, min_eq_right (le_of_not_ge h₁)]
        simp [originalGreen, h₁, hq₁, min_eq_right hs.2, max_eq_left hs.2,
          fundamental_right_boundary]
    · have hq₀ : q r = 0 := max_eq_left ((min_le_left _ _).trans (le_of_not_gt h₀))
      simp [originalGreen, h₀, hq₀, min_eq_left hs.1.le, max_eq_right hs.1.le,
        recessiveSolution]
  · simpa [originalGreen, hs] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))

theorem originalGreen_bound (f : ℝ → ℝ)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c : ℝ} (hc : 0 < c) (r s : ℝ) :
    ‖originalGreen f c r s‖ ≤ (2 * c)⁻¹ := by
  unfold originalGreen
  split_ifs with h
  · obtain ⟨hn, hb⟩ := dirichletImageGreen_bounds hc
      (profileClock_nonneg f hpos h.1) (profileClock_nonneg f hpos h.2)
    rwa [Real.norm_of_nonneg hn]
  · simp only [norm_zero]
    positivity

theorem originalGreen_boundary (f : ℝ → ℝ)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (c s : ℝ) :
    originalGreen f c 0 s = 0 ∧ originalGreen f c 1 s = 0 := by
  constructor
  · simp [originalGreen]
  · by_cases hs : s ∈ Ioc (0 : ℝ) 1
    · rw [originalGreen, if_pos (show (1:ℝ) ∈ Ioc 0 1 ∧ s ∈ Ioc 0 1 from ⟨by simp, hs⟩), profileClock_one,
        (dirichletImageGreen_boundary c (profileClock f s) (profileClock_nonneg f hpos hs)).1]
    · simp [originalGreen, hs]

theorem weightedGreen_conjugate (f : ℝ → ℝ) (c r s : ℝ) :
    weightedGreen f c r s = sqrt (f r) * originalGreen f c r s * sqrt (f s) := by
  unfold weightedGreen originalGreen
  split_ifs <;> simp

def originalGreenResponse (f : ℝ → ℝ) (c : ℝ) (u : RealRadialL2) (r : ℝ) : ℝ :=
  ∫ s, originalGreen f c r s * (sqrt (f s) * u s) ∂radialMeasure

theorem originalGreenResponse_continuous (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c : ℝ} (hc : 0 < c)
    (hTip : Tendsto (profileClock f) (𝓝[>] (0 : ℝ)) atTop) (u : RealRadialL2) :
    Continuous (originalGreenResponse f c u) := by
  apply continuous_of_dominated (bound := fun s => (2 * c)⁻¹ * ‖sqrt (f s) * u s‖)
  · intro r
    exact (((originalGreen_measurable f hf hpos c).comp
      (measurable_const.prodMk measurable_id)).mul
      ((Real.continuous_sqrt.comp hf).measurable.mul
        (Lp.stronglyMeasurable u).measurable)).aestronglyMeasurable
  · exact fun r => Eventually.of_forall fun s => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (originalGreen_bound f hpos hc r s) (norm_nonneg _)
  · exact (weightedRadial_product_integrable f hf u).norm.const_mul _
  · exact Eventually.of_forall fun s =>
      (originalGreen_continuous f hf hpos hc hTip s).mul continuous_const

theorem originalGreenResponse_boundary (f : ℝ → ℝ)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (c : ℝ) (u : RealRadialL2) :
    originalGreenResponse f c u 0 = 0 ∧ originalGreenResponse f c u 1 = 0 := by
  constructor
  · simp [originalGreenResponse, (originalGreen_boundary f hpos c _).1]
  · simp [originalGreenResponse, (originalGreen_boundary f hpos c _).2]

theorem weightedGreenOperator_original_coe (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B) (u : RealRadialL2) :
    ∀ᵐ r ∂radialMeasure, weightedGreenOperator f hf hpos hc hB hbound u r =
      sqrt (f r) * originalGreenResponse f c u r := by
  filter_upwards [weightedGreenOperator_coe f hf hpos hc hB hbound u] with r hr
  rw [hr, originalGreenResponse, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  rw [weightedGreen_conjugate]
  ring

/-- A nonzero Green eigenvalue has a genuine continuous original
weighted-space representative with both endpoint traces. -/
theorem weightedGreen_eigenmode_representative (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B e : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B)
    (hTip : Tendsto (profileClock f) (𝓝[>] (0 : ℝ)) atTop)
    (he : e ≠ 0) (u : RealRadialL2)
    (hEig : weightedGreenOperator f hf hpos hc hB hbound u = e • u) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ ψ 0 = 0 ∧ ψ 1 = 0 ∧
      (∀ᵐ r ∂radialMeasure, u r = sqrt (f r) * ψ r) ∧
      ∀ r, ψ r = originalGreenResponse f c u r / e := by
  let ψ := fun r => originalGreenResponse f c u r / e
  have hC : Continuous ψ := (originalGreenResponse_continuous f hf hpos hc hTip u).div_const e
  obtain ⟨h0, h1⟩ := originalGreenResponse_boundary f hpos c u
  refine ⟨ψ, hC, by simp [ψ, h0], by simp [ψ, h1], ?_, fun _ => rfl⟩
  filter_upwards [weightedGreenOperator_original_coe f hf hpos hc hB hbound u,
    Lp.coeFn_smul e u] with r hr hs
  rw [hEig, hs, Pi.smul_apply, smul_eq_mul] at hr
  calc
    u r = (sqrt (f r) * originalGreenResponse f c u r) / e :=
      (eq_div_iff he).mpr ((mul_comm _ _).trans hr)
    _ = sqrt (f r) * ψ r := by dsimp [ψ]; ring

end UV.WeightedRadial

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted radial smoothing audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadial.recessiveSolution_continuous,
    `UV.WeightedRadial.originalGreen_measurable,
    `UV.WeightedRadial.originalGreen_eq_fundamental,
    `UV.WeightedRadial.originalGreen_continuous,
    `UV.WeightedRadial.originalGreen_bound,
    `UV.WeightedRadial.originalGreen_boundary,
    `UV.WeightedRadial.weightedGreen_conjugate,
    `UV.WeightedRadial.originalGreenResponse_continuous,
    `UV.WeightedRadial.originalGreenResponse_boundary,
    `UV.WeightedRadial.weightedGreenOperator_original_coe,
    `UV.WeightedRadial.weightedGreen_eigenmode_representative]
  for name in roots do
    unless env.contains name do throwError "Missing weighted radial smoothing root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted radial smoothing axiom {dependency}"
  Lean.logInfo m!"Weighted radial smoothing roots passed: {roots.size}"
  Lean.logInfo m!"Weighted radial smoothing namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted radial smoothing transitive axioms: {state.axioms.toList}"
