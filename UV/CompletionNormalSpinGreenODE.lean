import UV.CompletionNormalSpinGreen
import Lean.Util.CollectAxioms

/-! The original differential equation for the explicit spin Green
response. The Wronskian fixes its source term exactly, and splitting
the integral at its evaluation radius identifies the differential
formula with the actual kernel integral.
-/

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology

namespace UV.NormalSpin

def greenApplied (ν : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (rightSolution ν r * (∫ s in (0 : ℝ)..r, leftSolution ν s * f s) +
    leftSolution ν r * (∫ s in r..(1 : ℝ), rightSolution ν s * f s)) / normalization ν

def greenGradient (ν : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (rightGradient ν r * (∫ s in (0 : ℝ)..r, leftSolution ν s * f s) +
    leftGradient ν r * (∫ s in r..(1 : ℝ), rightSolution ν s * f s)) / normalization ν

theorem green_solves {ν : ℝ} (hν : 0 < ν) (f : ℝ → ℝ) (hf : Continuous f)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (greenApplied ν f) (greenGradient ν f r) r ∧
      HasDerivAt (greenGradient ν f) (potential ν r * greenApplied ν f r - f r) r := by
  let U := fun x => ∫ s in (0 : ℝ)..x, leftSolution ν s * f s
  let V := fun x => ∫ s in x..(1 : ℝ), rightSolution ν s * f s
  have hmL : ContinuousOn (fun s => leftSolution ν s * f s) (Ioi 0) :=
    fun s hs => ((left_derivative ν hs).continuousAt.mul hf.continuousAt).continuousWithinAt
  have hmR : ContinuousOn (fun s => rightSolution ν s * f s) (Ioi 0) :=
    fun s hs => ((right_derivative ν hs).continuousAt.mul hf.continuousAt).continuousWithinAt
  have hU : HasDerivAt U (leftSolution ν r * f r) r := by
    apply intervalIntegral.integral_hasDerivAt_right
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.1.le]
      exact (left_continuousOn hν).mul hf.continuousOn
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hmL r hr.1
    · exact (left_derivative ν hr.1).continuousAt.mul hf.continuousAt
  have hV : HasDerivAt V (-(rightSolution ν r * f r)) r := by
    apply intervalIntegral.integral_hasDerivAt_left
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.2.le]
      exact hmR.mono fun _ hs => hr.1.trans_le hs.1
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hmR r hr.1
    · exact (right_derivative ν hr.1).continuousAt.mul hf.continuousAt
  constructor
  · convert (((right_derivative ν hr.1).mul hU).add
      ((left_derivative ν hr.1).mul hV)).div_const (normalization ν) using 1
    change (_+_)/normalization ν = (_+_)/normalization ν
    dsimp only [U, V]
    ring
  · convert (((right_laplacian hν hr.1).mul hU).add
      ((left_laplacian hν hr.1).mul hV)).div_const (normalization ν) using 1
    change potential ν r *
      ((rightSolution ν r*U r + leftSolution ν r*V r)/normalization ν) - f r = _
    change _ = ((potential ν r*rightSolution ν r*U r +
      rightGradient ν r*(leftSolution ν r*f r)) +
      (potential ν r*leftSolution ν r*V r +
      leftGradient ν r*(-(rightSolution ν r*f r))))/normalization ν
    field_simp [(normalization_positive hν).ne']
    linear_combination (f r) * (wronskian hν hr.1)

theorem green_dirichlet_values (ν s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    green ν 0 s = 0 ∧ green ν 1 s = 0 := by
  simp only [green, min_eq_left hs.1, max_eq_right hs.1,
    min_eq_right hs.2, max_eq_left hs.2, left_zero, right_one,
    zero_mul, mul_zero, zero_div, and_self]

theorem greenApplied_eq_integral {ν : ℝ} (hν : 0 < ν)
    (f : ℝ → ℝ) (hf : Continuous f) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    greenApplied ν f r = ∫ s in (0 : ℝ)..1, green ν r s * f s := by
  let L := fun s => rightSolution ν r / normalization ν * (leftSolution ν s * f s)
  let R := fun s => leftSolution ν r / normalization ν * (rightSolution ν s * f s)
  have h₁ (s : ℝ) (hs : s ∈ uIcc 0 r) : green ν r s * f s = L s := by
    rw [uIcc_of_le hr.1.le] at hs
    unfold green L
    rw [min_eq_right hs.2, max_eq_left hs.2]
    ring
  have h₂ (s : ℝ) (hs : s ∈ uIcc r 1) : green ν r s * f s = R s := by
    rw [uIcc_of_le hr.2.le] at hs
    unfold green R
    rw [min_eq_left hs.1, max_eq_right hs.1]
    ring
  have hL : IntervalIntegrable (fun s => green ν r s * f s) volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.congr (f := L) _ h₁
    rw [uIcc_of_le hr.1.le]
    exact continuousOn_const.mul ((left_continuousOn hν).mul hf.continuousOn)
  have hR : IntervalIntegrable (fun s => green ν r s * f s) volume r 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.congr (f := R) _ h₂
    rw [uIcc_of_le hr.2.le]
    have hm : ContinuousOn (rightSolution ν) (Icc r 1) :=
      fun s hs => (right_derivative ν (hr.1.trans_le hs.1)).continuousAt.continuousWithinAt
    exact continuousOn_const.mul (hm.mul hf.continuousOn)
  rw [← intervalIntegral.integral_add_adjacent_intervals hL hR,
    intervalIntegral.integral_congr h₁, intervalIntegral.integral_congr h₂]
  dsimp only [L, R, greenApplied]
  simp only [intervalIntegral.integral_const_mul]
  ring

end UV.NormalSpin

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Normal spin Green ODE audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.NormalSpin.green_solves,
    `UV.NormalSpin.green_dirichlet_values,
    `UV.NormalSpin.greenApplied_eq_integral]
  for name in roots do
    unless env.contains name do throwError "Missing normal spin Green ODE root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved normal spin Green ODE axiom {dependency}"
  Lean.logInfo m!"Normal spin Green ODE roots passed: {roots.size}"
  Lean.logInfo m!"Normal spin Green ODE namespace audit passed: {names.length}"
  Lean.logInfo m!"Normal spin Green ODE transitive axioms: {state.axioms.toList}"
