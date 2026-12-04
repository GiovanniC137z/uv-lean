import UV.CompletionWeightedRadialGreenIdentity
import UV.CompletionWeightedRadialTestSpace
import Mathlib.Analysis.Calculus.Deriv.Support
import Lean.Util.CollectAxioms

/-! Literal differential data of the original weighted smooth tests.

The profile needs only C1 regularity in the interior. The force below
is -(f psi')'+c² psi/f, divided by sqrt(f) for ordinary L2. Compact
support of the test removes every possible endpoint singularity; no
extra regularity of the profile at its constant continuation is used.
-/

noncomputable section
open MeasureTheory Set Real Filter
open UV.CollarEigenmode (RealRadialL2 regularRadial regularRadial_coe)
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.ExpandedRadialOperator (radialTests)
open scoped ContDiff Topology

namespace UV.WeightedRadial

theorem radial_deriv_tsupport (ψ : ℝ → ℝ) : tsupport (deriv ψ) ⊆ tsupport ψ := by
  exact closure_minimal support_deriv_subset (isClosed_tsupport ψ)

theorem interior_multiplier_continuous (p ψ : ℝ → ℝ)
    (hp : ContinuousOn p (Ioo (0 : ℝ) 1)) (hψ : Continuous ψ)
    (hs : tsupport ψ ⊆ Ioo (0 : ℝ) 1) :
    Continuous (fun r => p r * ψ r) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr : r ∈ Ioo (0 : ℝ) 1
  · exact (hp.continuousAt (isOpen_Ioo.mem_nhds hr)).mul hψ.continuousAt
  · have hz : ψ =ᶠ[𝓝 r] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hr (hs h))
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hz] with x hx
    simp only [Pi.zero_apply] at hx
    simp only [hx, mul_zero]

def weightedTestFlux (f ψ : ℝ → ℝ) (r : ℝ) : ℝ := f r * deriv ψ r

def weightedTestDensity (f : ℝ → ℝ) (c : ℝ) (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  c ^ 2 * (f r)⁻¹ * ψ r -
    (deriv f r * deriv ψ r + f r * deriv (deriv ψ) r)

def weightedTestForcing (f : ℝ → ℝ) (c : ℝ) (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  weightedTestDensity f c ψ r / sqrt (f r)

theorem weightedTestFlux_continuous (f : ℝ → ℝ) (hf : Continuous f) (ψ : radialTests) :
    Continuous (weightedTestFlux f ψ) :=
  hf.mul (ψ.property.1.continuous_deriv (by simp))

theorem weightedTestFlux_tsupport (f ψ : ℝ → ℝ) :
    tsupport (weightedTestFlux f ψ) ⊆ tsupport ψ :=
  tsupport_mul_subset_right.trans (radial_deriv_tsupport ψ)

theorem weightedTestDensity_tsupport (f : ℝ → ℝ) (c : ℝ) (ψ : ℝ → ℝ) :
    tsupport (weightedTestDensity f c ψ) ⊆ tsupport ψ := by
  apply closure_minimal _ (isClosed_tsupport ψ)
  intro r hr
  by_contra hs
  have hψ : ψ r = 0 := image_eq_zero_of_notMem_tsupport hs
  have hd : deriv ψ r = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hs (radial_deriv_tsupport ψ h))
  have hdd : deriv (deriv ψ) r = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hs (radial_deriv_tsupport ψ (radial_deriv_tsupport (deriv ψ) h)))
  exact hr (by simp [weightedTestDensity, hψ, hd, hdd])

theorem weightedTestForcing_tsupport (f : ℝ → ℝ) (c : ℝ) (ψ : ℝ → ℝ) :
    tsupport (weightedTestForcing f c ψ) ⊆ tsupport ψ := by
  unfold weightedTestForcing
  simp only [div_eq_mul_inv]
  exact tsupport_mul_subset_left.trans (weightedTestDensity_tsupport f c ψ)

theorem weightedTestDensity_continuous (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r) (c : ℝ) (ψ : radialTests) :
    Continuous (weightedTestDensity f c ψ) := by
  have hfirst : Continuous (fun r => c ^ 2 * (f r)⁻¹ * ψ r) :=
    interior_multiplier_continuous _ _
      (continuousOn_const.mul (hf.continuousOn.inv₀ fun r hr => (hpos r hr).ne'))
      ψ.property.1.continuous ψ.property.2
  have hsecond : Continuous (fun r => deriv f r * deriv ψ r) :=
    interior_multiplier_continuous _ _
      (hf1.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num))
      (ψ.property.1.continuous_deriv (by simp))
      ((radial_deriv_tsupport ψ).trans ψ.property.2)
  have hthird : Continuous (fun r => f r * deriv (deriv ψ) r) :=
    hf.mul ((contDiff_infty_iff_deriv.mp ψ.property.1).2.continuous_deriv (by simp))
  exact hfirst.sub (hsecond.add hthird)

theorem weightedTestForcing_continuous (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r) (c : ℝ) (ψ : radialTests) :
    Continuous (weightedTestForcing f c ψ) := by
  have h := interior_multiplier_continuous
    (fun r => (sqrt (f r))⁻¹) (weightedTestDensity f c ψ)
    ((Real.continuous_sqrt.comp hf).continuousOn.inv₀
      fun r hr => (Real.sqrt_pos.mpr (hpos r hr)).ne')
    (weightedTestDensity_continuous f hf hf1 hpos c ψ)
    ((weightedTestDensity_tsupport f c ψ).trans ψ.property.2)
  change Continuous (fun r => weightedTestDensity f c ψ r / sqrt (f r))
  simpa only [div_eq_mul_inv, mul_comm] using h

theorem weightedTest_first_equation (f : ℝ → ℝ)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r) (ψ : radialTests)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (ψ : ℝ → ℝ) ((f r)⁻¹ * weightedTestFlux f ψ r) r := by
  have h := (ψ.property.1.differentiable (by simp)).differentiableAt.hasDerivAt
    (x := r)
  simpa only [weightedTestFlux, ← mul_assoc, inv_mul_cancel₀ (hpos r hr).ne', one_mul]
    using h

theorem weightedTest_flux_equation (f : ℝ → ℝ)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1)) (c : ℝ) (ψ : radialTests)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (weightedTestFlux f ψ)
      (c ^ 2 * (f r)⁻¹ * ψ r - weightedTestDensity f c ψ r) r := by
  have hd := (hf1.differentiableOn_one.differentiableAt
    (isOpen_Ioo.mem_nhds hr)).hasDerivAt
  have hdd := ((contDiff_infty_iff_deriv.mp ψ.property.1).2.differentiable
    (by simp)).differentiableAt.hasDerivAt (x := r)
  convert hd.mul hdd using 1
  simp only [weightedTestDensity]
  ring

/-- The unweighted force is the conjugate of the literal original
radial expression, at every interior point. -/
theorem weightedTestForcing_expression (f : ℝ → ℝ)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r) (c : ℝ) (ψ : radialTests)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    weightedTestForcing f c ψ r =
      sqrt (f r) * (-(f r)⁻¹ * deriv (weightedTestFlux f ψ) r +
        c ^ 2 * (f r)⁻¹ ^ 2 * ψ r) := by
  have hd := (weightedTest_flux_equation f hf1 c ψ hr).deriv
  have hsq := Real.sq_sqrt (hpos r hr).le
  have hs : sqrt (f r) ≠ 0 := (Real.sqrt_pos.mpr (hpos r hr)).ne'
  have hinv : (sqrt (f r))⁻¹ = sqrt (f r) * (f r)⁻¹ := by
    apply mul_left_cancel₀ hs
    rw [mul_inv_cancel₀ hs, ← mul_assoc, ← pow_two, hsq,
      mul_inv_cancel₀ (hpos r hr).ne']
  rw [weightedTestForcing, hd, div_eq_mul_inv, hinv]
  ring

/-- Actual smooth test data satisfy the previously derived Green
identity. The force and flux here are definitions, not hypotheses. -/
theorem weightedTest_green_inverse_interval (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c a b r : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hb : b < 1) (hr : r ∈ Icc a b)
    (ψ : radialTests) (hs : tsupport (ψ : ℝ → ℝ) ⊆ Ioo a b) :
    (∫ s in a..b, dirichletImageGreen c (profileClock f r) (profileClock f s) *
      weightedTestDensity f c ψ s) = ψ r := by
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 :=
    fun _ hx => ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  have hψa : ψ a = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl a) (hs h).1)
  have hψb : ψ b = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl b) (hs h).2)
  have hηa : weightedTestFlux f ψ a = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl a) (hs (weightedTestFlux_tsupport f ψ h)).1)
  have hηb : weightedTestFlux f ψ b = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl b) (hs (weightedTestFlux_tsupport f ψ h)).2)
  exact imageGreen_inverse_interval f hf hpos hc ha hr ψ (weightedTestFlux f ψ)
    (weightedTestDensity f c ψ)
    (weightedTestDensity_continuous f hf hf1 (fun x hx => hpos x hx.1) c ψ).continuousOn
    (fun x hx => weightedTest_first_equation f (fun y hy => hpos y hy.1) ψ (hsub hx))
    (fun x hx => weightedTest_flux_equation f hf1 c ψ (hsub hx))
    hψa hηa hψb hηb

end UV.WeightedRadial

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted radial test-data audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadial.radial_deriv_tsupport,
    `UV.WeightedRadial.interior_multiplier_continuous,
    `UV.WeightedRadial.weightedTestFlux_continuous,
    `UV.WeightedRadial.weightedTestFlux_tsupport,
    `UV.WeightedRadial.weightedTestDensity_tsupport,
    `UV.WeightedRadial.weightedTestForcing_tsupport,
    `UV.WeightedRadial.weightedTestDensity_continuous,
    `UV.WeightedRadial.weightedTestForcing_continuous,
    `UV.WeightedRadial.weightedTest_first_equation,
    `UV.WeightedRadial.weightedTest_flux_equation,
    `UV.WeightedRadial.weightedTestForcing_expression,
    `UV.WeightedRadial.weightedTest_green_inverse_interval]
  for name in roots do
    unless env.contains name do throwError "Missing weighted radial test-data root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted radial test-data axiom {dependency}"
  Lean.logInfo m!"Weighted radial test-data roots passed: {roots.size}"
  Lean.logInfo m!"Weighted radial test-data namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted radial test-data transitive axioms: {state.axioms.toList}"
