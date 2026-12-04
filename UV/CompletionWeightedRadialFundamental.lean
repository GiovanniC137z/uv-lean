import UV.CompletionWeightedRadialGreen
import Lean.Util.CollectAxioms

/-! Fundamental solutions and the exact weighted Green normalization.

For a positive continuous radius f, the flux is f times the radial
derivative. The two explicit solutions have flux derivative c²/f times
their value. Their weighted Wronskian is 2c, so the left-minus-right
flux jump of the Green kernel is exactly one. These are differential
identities for the actual profile, not a comparison potential.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology

namespace UV.WeightedRadial

def leftSolution (f : ℝ → ℝ) (c r : ℝ) : ℝ := Real.exp (-c * profileClock f r)

def rightSolution (f : ℝ → ℝ) (c r : ℝ) : ℝ :=
  Real.exp (c * profileClock f r) - Real.exp (-c * profileClock f r)

def leftFlux (f : ℝ → ℝ) (c r : ℝ) : ℝ := c * leftSolution f c r

def rightFlux (f : ℝ → ℝ) (c r : ℝ) : ℝ :=
  -c * (Real.exp (c * profileClock f r) + Real.exp (-c * profileClock f r))

theorem leftSolution_hasDerivAt (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (leftSolution f c) ((f r)⁻¹ * leftFlux f c r) r := by
  convert ((profileClock_hasDerivAt f hf hpos hr).const_mul (-c)).exp using 1
  simp only [leftSolution, leftFlux]
  ring

theorem rightSolution_hasDerivAt (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (rightSolution f c) ((f r)⁻¹ * rightFlux f c r) r := by
  convert (((profileClock_hasDerivAt f hf hpos hr).const_mul c).exp).sub
    (((profileClock_hasDerivAt f hf hpos hr).const_mul (-c)).exp) using 1
  simp only [rightFlux]
  ring

theorem leftFlux_hasDerivAt (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (leftFlux f c) (c ^ 2 * (f r)⁻¹ * leftSolution f c r) r := by
  convert (leftSolution_hasDerivAt f hf hpos c hr).const_mul c using 1
  simp only [leftFlux]
  ring

theorem rightFlux_hasDerivAt (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (rightFlux f c) (c ^ 2 * (f r)⁻¹ * rightSolution f c r) r := by
  convert ((((profileClock_hasDerivAt f hf hpos hr).const_mul c).exp).add
    (((profileClock_hasDerivAt f hf hpos hr).const_mul (-c)).exp)).const_mul (-c) using 1
  simp only [rightSolution]
  ring

theorem fundamental_flux_identity (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    f r * deriv (leftSolution f c) r = leftFlux f c r ∧
      f r * deriv (rightSolution f c) r = rightFlux f c r := by
  rw [(leftSolution_hasDerivAt f hf hpos c hr).deriv,
    (rightSolution_hasDerivAt f hf hpos c hr).deriv]
  simp only [← mul_assoc, mul_inv_cancel₀ (hpos r hr).ne', one_mul, and_self]

theorem fundamental_wronskian (f : ℝ → ℝ) (c r : ℝ) :
    leftFlux f c r * rightSolution f c r -
      leftSolution f c r * rightFlux f c r = 2 * c := by
  have he : Real.exp (-c * profileClock f r) * Real.exp (c * profileClock f r) = 1 := by
    rw [← Real.exp_add]
    simp
  unfold leftFlux rightFlux rightSolution leftSolution
  linear_combination (2 * c) * he

@[simp] theorem fundamental_right_boundary (f : ℝ → ℝ) (c : ℝ) :
    rightSolution f c 1 = 0 := by simp [rightSolution]

@[simp] theorem fundamental_left_boundary (f : ℝ → ℝ) (c : ℝ) :
    leftSolution f c 1 = 1 := by simp [leftSolution]

theorem profile_inverse_intervalIntegrable_between (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IntervalIntegrable (fun x => (f x)⁻¹) volume r s := by
  apply ContinuousOn.intervalIntegrable
  exact (profile_inverse_continuousOn f hf hpos).mono
    fun x hx => (lt_min hr hs).trans_le hx.1

theorem profileClock_sub (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    profileClock f r - profileClock f s = ∫ x in r..s, (f x)⁻¹ := by
  rw [profileClock, if_pos hr, profileClock, if_pos hs]
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (profile_inverse_intervalIntegrable_between f hf hpos hr hs)
    (profile_inverse_intervalIntegrable f hf hpos hs)
  linarith only [hi]

theorem profileClock_antitone (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) : AntitoneOn (profileClock f) (Ioi 0) := by
  intro r hr s hs hrs
  have hi : 0 ≤ ∫ x in r..s, (f x)⁻¹ :=
    intervalIntegral.integral_nonneg hrs fun x hx =>
      (inv_pos.mpr (hpos x (hr.trans_le hx.1))).le
  rw [← profileClock_sub f hf hpos hr hs] at hi
  exact sub_nonneg.mp hi

/-- In the ordered radial region the image formula is precisely the
product of the recessive solution and the outer Dirichlet solution. -/
theorem imageGreen_eq_fundamental_product (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (c : ℝ) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s) :
    dirichletImageGreen c (profileClock f r) (profileClock f s) =
      leftSolution f c r * rightSolution f c s / (2 * c) := by
  have hclock := profileClock_antitone f hf hpos hr hs hrs
  have hdiff : Real.exp (-c * profileClock f r) * Real.exp (c * profileClock f s) =
      Real.exp (-c * (profileClock f r - profileClock f s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsum : Real.exp (-c * profileClock f r) * Real.exp (-c * profileClock f s) =
      Real.exp (-c * (profileClock f r + profileClock f s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [dirichletImageGreen, abs_of_nonneg (sub_nonneg.mpr hclock),
    leftSolution, rightSolution, mul_sub, hdiff, hsum]

theorem weightedGreen_eq_fundamental_product (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (c : ℝ) {r s : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1) (hrs : r ≤ s) :
    weightedGreen f c r s = Real.sqrt (f r) *
      (leftSolution f c r * rightSolution f c s / (2 * c)) * Real.sqrt (f s) := by
  rw [weightedGreen, if_pos ⟨hr, hs⟩,
    imageGreen_eq_fundamental_product f hf hpos c hr.1 hs.1 hrs]

/-- The flux of the un-conjugated Green kernel has the unit jump
required by -(f psi')' + c²/f psi. -/
theorem fundamental_green_flux_jump (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    (leftFlux f c r * rightSolution f c r) / (2 * c) -
      (leftSolution f c r * rightFlux f c r) / (2 * c) = 1 := by
  rw [← sub_div, fundamental_wronskian, div_self (by positivity : 2 * c ≠ 0)]

end UV.WeightedRadial

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted radial fundamental audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadial.leftSolution_hasDerivAt,
    `UV.WeightedRadial.rightSolution_hasDerivAt,
    `UV.WeightedRadial.leftFlux_hasDerivAt,
    `UV.WeightedRadial.rightFlux_hasDerivAt,
    `UV.WeightedRadial.fundamental_flux_identity,
    `UV.WeightedRadial.fundamental_wronskian,
    `UV.WeightedRadial.fundamental_right_boundary,
    `UV.WeightedRadial.fundamental_left_boundary,
    `UV.WeightedRadial.profile_inverse_intervalIntegrable_between,
    `UV.WeightedRadial.profileClock_sub,
    `UV.WeightedRadial.profileClock_antitone,
    `UV.WeightedRadial.imageGreen_eq_fundamental_product,
    `UV.WeightedRadial.weightedGreen_eq_fundamental_product,
    `UV.WeightedRadial.fundamental_green_flux_jump]
  for name in roots do
    unless env.contains name do throwError "Missing weighted radial fundamental root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted radial fundamental axiom {dependency}"
  Lean.logInfo m!"Weighted radial fundamental roots passed: {roots.size}"
  Lean.logInfo m!"Weighted radial fundamental namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted radial fundamental transitive axioms: {state.axioms.toList}"
