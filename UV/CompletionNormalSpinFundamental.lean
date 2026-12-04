import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-! Literal zero-energy solutions for the repulsive normal-spin sector.

For positive nu the potential is nu²/r⁸+4 nu/r⁵, without the
additional 2/r² of the scalar quartic collar. The regular solution
is exp(nu/(3r³)) times the integral of exp(-2nu/(3s³)) from zero.
The other solution vanishes at one. Their exact Wronskian supplies
the Green delta normalization. The primitive integrand is an actual
globally smooth function, including its zero extension at the tip.
-/

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff

namespace UV.NormalSpin

def potential (ν r : ℝ) : ℝ := ν^2/r^8 + 4*ν/r^5

def weight (ν r : ℝ) : ℝ := expNegInvGlue (3*r^3/(2*ν))

def growth (ν r : ℝ) : ℝ := exp (ν/(3*r^3))

def primitive (ν r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, weight ν s

def normalization (ν : ℝ) : ℝ := primitive ν 1

def leftSolution (ν r : ℝ) : ℝ := growth ν r * primitive ν r

def rightSolution (ν r : ℝ) : ℝ := growth ν r * (normalization ν - primitive ν r)

def leftGradient (ν r : ℝ) : ℝ :=
  (-ν/r^4)*leftSolution ν r + growth ν r*weight ν r

def rightGradient (ν r : ℝ) : ℝ :=
  (-ν/r^4)*rightSolution ν r - growth ν r*weight ν r

theorem weight_contDiff (ν : ℝ) : ContDiff ℝ ∞ (weight ν) :=
  expNegInvGlue.contDiff.comp ((contDiff_const.mul (contDiff_id.pow 3)).div_const (2*ν))

theorem weight_continuous (ν : ℝ) : Continuous (weight ν) :=
  (weight_contDiff ν).continuous

theorem weight_nonnegative (ν r : ℝ) : 0 ≤ weight ν r :=
  expNegInvGlue.nonneg _

theorem weight_of_positive {ν r : ℝ} (hν : 0 < ν) (hr : 0 < r) :
    weight ν r = exp (-2*ν/(3*r^3)) := by
  unfold weight expNegInvGlue
  rw [if_neg (not_le.mpr (by positivity : 0 < 3*r^3/(2*ν)))]
  congr 1
  field_simp

theorem weight_positive {ν r : ℝ} (hν : 0 < ν) (hr : 0 < r) :
    0 < weight ν r := by
  rw [weight_of_positive hν hr]
  exact exp_pos _

theorem weight_zero {ν : ℝ} : weight ν 0 = 0 := by
  norm_num [weight, expNegInvGlue.zero]

theorem weight_monotone_on {ν : ℝ} (hν : 0 < ν) : MonotoneOn (weight ν) (Ici 0) := by
  intro r hr s hs hrs
  apply expNegInvGlue.monotone
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs 3) (by norm_num)) (by positivity)

theorem primitive_derivative (ν r : ℝ) : HasDerivAt (primitive ν) (weight ν r) r :=
  intervalIntegral.integral_hasDerivAt_right
    ((weight_continuous ν).intervalIntegrable 0 r)
    (weight_continuous ν).aestronglyMeasurable.stronglyMeasurableAtFilter
    (weight_continuous ν).continuousAt

theorem primitive_continuous (ν : ℝ) : Continuous (primitive ν) :=
  (show Differentiable ℝ (primitive ν) from fun r => (primitive_derivative ν r).differentiableAt).continuous

theorem primitive_zero (ν : ℝ) : primitive ν 0 = 0 := by simp [primitive]

theorem primitive_nonnegative (ν : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ primitive ν r :=
  intervalIntegral.integral_nonneg_of_forall hr (weight_nonnegative ν)

theorem primitive_positive {ν r : ℝ} (hν : 0 < ν) (hr : 0 < r) :
    0 < primitive ν r :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((weight_continuous ν).intervalIntegrable 0 r)
    (fun _ hs => weight_positive hν hs.1) hr

theorem normalization_positive {ν : ℝ} (hν : 0 < ν) : 0 < normalization ν :=
  primitive_positive hν zero_lt_one

theorem primitive_complement (ν r : ℝ) :
    normalization ν - primitive ν r = ∫ s in r..(1 : ℝ), weight ν s := by
  have add := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((weight_continuous ν).intervalIntegrable 0 r)
    ((weight_continuous ν).intervalIntegrable r 1)
  change primitive ν r + (∫ s in r..(1 : ℝ), weight ν s) = normalization ν at add
  linarith

theorem growth_derivative (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (growth ν) ((-ν/r^4)*growth ν r) r := by
  have h := ((hasDerivAt_const r ν).div
    (((hasDerivAt_id r).pow 3).const_mul 3) (by positivity : 3*r^3 ≠ 0)).exp
  convert h using 1
  simp only [growth, Pi.pow_apply, Pi.div_apply, id_eq]
  field_simp
  ring

theorem growth_coefficient_derivative (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => -ν/s^4) (4*ν/r^5) r := by
  convert (hasDerivAt_const r (-ν)).div ((hasDerivAt_id r).pow 4)
    (pow_ne_zero 4 hr.ne') using 1
  simp only [Pi.pow_apply, id_eq]
  field_simp
  ring

theorem weight_derivative {ν r : ℝ} (hν : 0 < ν) (hr : 0 < r) :
    HasDerivAt (weight ν) ((2*ν/r^4)*weight ν r) r := by
  have h : HasDerivAt (growth (-2*ν)) ((2*ν/r^4)*weight ν r) r := by
    simpa only [growth, neg_mul, neg_neg, weight_of_positive hν hr] using
      growth_derivative (-2*ν) hr
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact weight_of_positive hν hs

theorem growth_square_weight {ν r : ℝ} (hν : 0 < ν) (hr : 0 < r) :
    growth ν r ^ 2 * weight ν r = 1 := by
  rw [weight_of_positive hν hr, growth, pow_two, ← exp_add, ← exp_add]
  rw [show ν/(3*r^3)+ν/(3*r^3)+(-2*ν/(3*r^3)) = 0 by ring, exp_zero]

theorem left_derivative (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (leftSolution ν) (leftGradient ν r) r := by
  convert (growth_derivative ν hr).mul (primitive_derivative ν r) using 1
  dsimp only [leftGradient, leftSolution]
  ring

theorem right_derivative (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (rightSolution ν) (rightGradient ν r) r := by
  convert (growth_derivative ν hr).mul
    ((hasDerivAt_const r (normalization ν)).sub (primitive_derivative ν r)) using 1
  dsimp only [rightGradient, rightSolution, Pi.sub_apply]
  ring

theorem left_laplacian {ν r : ℝ} (hν : 0 < ν) (hr : 0 < r) :
    HasDerivAt (leftGradient ν) (potential ν r * leftSolution ν r) r := by
  convert ((growth_coefficient_derivative ν hr).mul (left_derivative ν hr)).add
    ((growth_derivative ν hr).mul (weight_derivative hν hr)) using 1
  dsimp only [leftGradient, potential]
  field_simp
  ring

theorem right_laplacian {ν r : ℝ} (hν : 0 < ν) (hr : 0 < r) :
    HasDerivAt (rightGradient ν) (potential ν r * rightSolution ν r) r := by
  convert ((growth_coefficient_derivative ν hr).mul (right_derivative ν hr)).sub
    ((growth_derivative ν hr).mul (weight_derivative hν hr)) using 1
  dsimp only [rightGradient, potential]
  field_simp
  ring

theorem left_zero (ν : ℝ) : leftSolution ν 0 = 0 := by
  rw [leftSolution, primitive_zero, mul_zero]

theorem right_one (ν : ℝ) : rightSolution ν 1 = 0 := by
  simp only [rightSolution, normalization, sub_self, mul_zero]

theorem left_positive {ν r : ℝ} (hν : 0 < ν) (hr : 0 < r) :
    0 < leftSolution ν r := mul_pos (exp_pos _) (primitive_positive hν hr)

theorem right_positive {ν r : ℝ} (hν : 0 < ν) (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < rightSolution ν r := by
  rw [rightSolution, primitive_complement]
  apply mul_pos (exp_pos _)
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((weight_continuous ν).intervalIntegrable r 1)
    (fun _ hs => weight_positive hν (hr.1.trans hs.1)) hr.2

theorem wronskian {ν r : ℝ} (hν : 0 < ν) (hr : 0 < r) :
    leftGradient ν r * rightSolution ν r - leftSolution ν r * rightGradient ν r =
      normalization ν := by
  calc
    _ = (growth ν r ^ 2 * weight ν r) * normalization ν := by
      dsimp only [leftGradient, rightGradient, leftSolution, rightSolution]
      ring
    _ = normalization ν := by rw [growth_square_weight hν hr, one_mul]

end UV.NormalSpin

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Normal spin fundamental audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.NormalSpin.weight_contDiff,
    `UV.NormalSpin.weight_continuous,
    `UV.NormalSpin.weight_nonnegative,
    `UV.NormalSpin.weight_of_positive,
    `UV.NormalSpin.weight_positive,
    `UV.NormalSpin.weight_zero,
    `UV.NormalSpin.weight_monotone_on,
    `UV.NormalSpin.primitive_derivative,
    `UV.NormalSpin.primitive_continuous,
    `UV.NormalSpin.primitive_zero,
    `UV.NormalSpin.primitive_nonnegative,
    `UV.NormalSpin.primitive_positive,
    `UV.NormalSpin.normalization_positive,
    `UV.NormalSpin.primitive_complement,
    `UV.NormalSpin.growth_derivative,
    `UV.NormalSpin.growth_coefficient_derivative,
    `UV.NormalSpin.weight_derivative,
    `UV.NormalSpin.growth_square_weight,
    `UV.NormalSpin.left_derivative,
    `UV.NormalSpin.right_derivative,
    `UV.NormalSpin.left_laplacian,
    `UV.NormalSpin.right_laplacian,
    `UV.NormalSpin.left_zero,
    `UV.NormalSpin.right_one,
    `UV.NormalSpin.left_positive,
    `UV.NormalSpin.right_positive,
    `UV.NormalSpin.wronskian]
  for name in roots do
    unless env.contains name do throwError "Missing normal spin fundamental root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved normal spin fundamental axiom {dependency}"
  Lean.logInfo m!"Normal spin fundamental roots passed: {roots.size}"
  Lean.logInfo m!"Normal spin fundamental namespace audit passed: {names.length}"
  Lean.logInfo m!"Normal spin fundamental transitive axioms: {state.axioms.toList}"
