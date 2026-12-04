import UV.CompletionWeightedRadialFundamental
import Lean.Util.CollectAxioms

/-! Exact inversion on compact radial differential data.

Write eta=f psi' and rho=-(f psi')'+c² psi/f. The weighted
Lagrange identities integrate to the actual Green inverse. Neither
an inverse-operator identity nor an energy estimate is assumed.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology

namespace UV.WeightedRadial

theorem left_lagrange_identity (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (c : ℝ)
    (ψ η ρ : ℝ → ℝ) {r : ℝ} (hr : 0 < r)
    (hψ : HasDerivAt ψ ((f r)⁻¹ * η r) r)
    (hη : HasDerivAt η (c ^ 2 * (f r)⁻¹ * ψ r - ρ r) r) :
    HasDerivAt (fun x => leftFlux f c x * ψ x - leftSolution f c x * η x)
      (leftSolution f c r * ρ r) r := by
  convert ((leftFlux_hasDerivAt f hf hpos c hr).mul hψ).sub
    ((leftSolution_hasDerivAt f hf hpos c hr).mul hη) using 1
  ring

theorem right_lagrange_identity (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (c : ℝ)
    (ψ η ρ : ℝ → ℝ) {r : ℝ} (hr : 0 < r)
    (hψ : HasDerivAt ψ ((f r)⁻¹ * η r) r)
    (hη : HasDerivAt η (c ^ 2 * (f r)⁻¹ * ψ r - ρ r) r) :
    HasDerivAt (fun x => rightFlux f c x * ψ x - rightSolution f c x * η x)
      (rightSolution f c r * ρ r) r := by
  convert ((rightFlux_hasDerivAt f hf hpos c hr).mul hψ).sub
    ((rightSolution_hasDerivAt f hf hpos c hr).mul hη) using 1
  ring

def localGreenApplied (f : ℝ → ℝ) (c : ℝ) (ρ : ℝ → ℝ) (a b r : ℝ) : ℝ :=
  (rightSolution f c r * (∫ s in a..r, leftSolution f c s * ρ s) +
    leftSolution f c r * (∫ s in r..b, rightSolution f c s * ρ s)) / (2 * c)

/-- Two integrations of the literal flux equation give the inverse
formula, with compact-core boundary values at both integration ends. -/
theorem fundamental_green_inverse_interval (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c a b r : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hr : r ∈ Icc a b)
    (ψ η ρ : ℝ → ℝ) (hρ : ContinuousOn ρ (Icc a b))
    (hψ : ∀ x ∈ Icc a b, HasDerivAt ψ ((f x)⁻¹ * η x) x)
    (hη : ∀ x ∈ Icc a b, HasDerivAt η (c ^ 2 * (f x)⁻¹ * ψ x - ρ x) x)
    (hψa : ψ a = 0) (hηa : η a = 0) (hψb : ψ b = 0) (hηb : η b = 0) :
    localGreenApplied f c ρ a b r = ψ r := by
  have hL : (∫ x in a..r, leftSolution f c x * ρ x) =
      leftFlux f c r * ψ r - leftSolution f c r * η r := by
    have hd : ∀ x ∈ uIcc a r,
        HasDerivAt (fun x => leftFlux f c x * ψ x - leftSolution f c x * η x)
          (leftSolution f c x * ρ x) x := by
      intro x hx
      rw [uIcc_of_le hr.1] at hx
      have hab : x ∈ Icc a b := ⟨hx.1, hx.2.trans hr.2⟩
      exact left_lagrange_identity f hf hpos c ψ η ρ (ha.trans_le hx.1)
        (hψ x hab) (hη x hab)
    have hi : IntervalIntegrable (fun x => leftSolution f c x * ρ x) volume a r := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.1]
      intro x hx
      exact ((leftSolution_hasDerivAt f hf hpos c (ha.trans_le hx.1)).continuousAt.continuousWithinAt).mul ((hρ.mono fun y hy => ⟨hy.1, hy.2.trans hr.2⟩) x hx)
    simpa only [hψa, hηa, mul_zero, sub_self, sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have hR : (∫ x in r..b, rightSolution f c x * ρ x) =
      rightSolution f c r * η r - rightFlux f c r * ψ r := by
    have hd : ∀ x ∈ uIcc r b,
        HasDerivAt (fun x => rightFlux f c x * ψ x - rightSolution f c x * η x)
          (rightSolution f c x * ρ x) x := by
      intro x hx
      rw [uIcc_of_le hr.2] at hx
      have hab : x ∈ Icc a b := ⟨hr.1.trans hx.1, hx.2⟩
      exact right_lagrange_identity f hf hpos c ψ η ρ
        (ha.trans_le (hr.1.trans hx.1)) (hψ x hab) (hη x hab)
    have hi : IntervalIntegrable (fun x => rightSolution f c x * ρ x) volume r b := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.2]
      intro x hx
      exact ((rightSolution_hasDerivAt f hf hpos c (ha.trans_le (hr.1.trans hx.1))).continuousAt.continuousWithinAt).mul
          ((hρ.mono fun y hy => ⟨hr.1.trans hy.1, hy.2⟩) x hx)
    simpa only [hψb, hηb, mul_zero, sub_self, zero_sub, neg_sub] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [localGreenApplied, hL, hR]
  calc
    _ = ψ r * ((leftFlux f c r * rightSolution f c r -
        leftSolution f c r * rightFlux f c r) / (2 * c)) := by ring
    _ = ψ r := by
      rw [fundamental_wronskian, div_self (by positivity : 2 * c ≠ 0), mul_one]

theorem imageGreen_integral_split (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (c : ℝ)
    {a b r : ℝ} (ha : 0 < a) (hr : r ∈ Icc a b)
    (ρ : ℝ → ℝ) (hρ : ContinuousOn ρ (Icc a b)) :
    (∫ s in a..b, dirichletImageGreen c (profileClock f r) (profileClock f s) * ρ s) =
      localGreenApplied f c ρ a b r := by
  have hrc : 0 < r := ha.trans_le hr.1
  have hcont : ContinuousOn
      (fun s => dirichletImageGreen c (profileClock f r) (profileClock f s) * ρ s)
      (Icc a b) := by
    have hclock : ContinuousOn (profileClock f) (Icc a b) :=
      (profileClock_continuousOn f hf hpos).mono (fun _ hx => ha.trans_le hx.1)
    have hp : ContinuousOn (fun s : ℝ => (profileClock f r, profileClock f s)) (Icc a b) :=
      continuousOn_const.prodMk hclock
    have hk : ContinuousOn ((fun p : ℝ × ℝ => dirichletImageGreen c p.1 p.2) ∘
        (fun s : ℝ => (profileClock f r, profileClock f s))) (Icc a b) :=
      (dirichletImageGreen_continuous c).comp_continuousOn hp
    exact hk.mul hρ
  have hleft : IntervalIntegrable
      (fun s => dirichletImageGreen c (profileClock f r) (profileClock f s) * ρ s)
      volume a r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr.1]
    exact hcont.mono fun x hx => ⟨hx.1, hx.2.trans hr.2⟩
  have hright : IntervalIntegrable
      (fun s => dirichletImageGreen c (profileClock f r) (profileClock f s) * ρ s)
      volume r b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr.2]
    exact hcont.mono fun x hx => ⟨hr.1.trans hx.1, hx.2⟩
  have hL : (∫ s in a..r,
      dirichletImageGreen c (profileClock f r) (profileClock f s) * ρ s) =
      (rightSolution f c r / (2 * c)) * ∫ s in a..r, leftSolution f c s * ρ s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [uIcc_of_le hr.1] at hs
    rw [dirichletImageGreen_symmetric c (profileClock f r) (profileClock f s),
      imageGreen_eq_fundamental_product f hf hpos c (ha.trans_le hs.1) hrc hs.2]
    ring
  have hR : (∫ s in r..b,
      dirichletImageGreen c (profileClock f r) (profileClock f s) * ρ s) =
      (leftSolution f c r / (2 * c)) * ∫ s in r..b, rightSolution f c s * ρ s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [uIcc_of_le hr.2] at hs
    rw [imageGreen_eq_fundamental_product f hf hpos c hrc (hrc.trans_le hs.1) hs.1]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright, hL, hR]
  unfold localGreenApplied
  ring

/-- The image kernel inverts the displayed weighted differential
equation on compact radial data, with its exact normalization. -/
theorem imageGreen_inverse_interval (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c a b r : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hr : r ∈ Icc a b)
    (ψ η ρ : ℝ → ℝ) (hρ : ContinuousOn ρ (Icc a b))
    (hψ : ∀ x ∈ Icc a b, HasDerivAt ψ ((f x)⁻¹ * η x) x)
    (hη : ∀ x ∈ Icc a b, HasDerivAt η (c ^ 2 * (f x)⁻¹ * ψ x - ρ x) x)
    (hψa : ψ a = 0) (hηa : η a = 0) (hψb : ψ b = 0) (hηb : η b = 0) :
    (∫ s in a..b, dirichletImageGreen c (profileClock f r) (profileClock f s) * ρ s) = ψ r := by
  rw [imageGreen_integral_split f hf hpos c ha hr ρ hρ]
  exact fundamental_green_inverse_interval f hf hpos hc ha hr ψ η ρ hρ hψ hη
    hψa hηa hψb hηb

end UV.WeightedRadial

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted radial Green identity audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadial.left_lagrange_identity,
    `UV.WeightedRadial.right_lagrange_identity,
    `UV.WeightedRadial.fundamental_green_inverse_interval,
    `UV.WeightedRadial.imageGreen_integral_split,
    `UV.WeightedRadial.imageGreen_inverse_interval]
  for name in roots do
    unless env.contains name do throwError "Missing weighted radial Green identity root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted radial Green identity axiom {dependency}"
  Lean.logInfo m!"Weighted radial Green identity roots passed: {roots.size}"
  Lean.logInfo m!"Weighted radial Green identity namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted radial Green identity transitive axioms: {state.axioms.toList}"
