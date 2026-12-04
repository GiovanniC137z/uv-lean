import UV.CompletionWeightedRadialMomentStep
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Lean.Util.CollectAxioms

/-! Actual bounded regularizations of negative radial powers.
The extension through the tip is continuous on the whole real line;
the required derivative formula is proved on the original open interval. -/

noncomputable section
open MeasureTheory Set Real Filter
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open scoped Topology

namespace UV.WeightedRadialSource

def regularizedMomentWeight (ε t r : ℝ) : ℝ :=
  (ε + max 0 r) ^ (-t / 2)

def regularizedMomentDerivative (ε t r : ℝ) : ℝ :=
  (-t / 2) * (ε + max 0 r) ^ (-t / 2 - 1)

theorem regularizedMomentWeight_continuous {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    Continuous (regularizedMomentWeight ε t) := by
  apply (continuous_const.add (continuous_const.max continuous_id)).rpow_const
  intro r
  exact Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hε (le_max_left 0 r)))

theorem regularizedMomentDerivative_continuous {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    Continuous (regularizedMomentDerivative ε t) := by
  apply continuous_const.mul
  apply (continuous_const.add (continuous_const.max continuous_id)).rpow_const
  intro r
  exact Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hε (le_max_left 0 r)))

theorem regularizedMomentWeight_hasDerivAt {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (regularizedMomentWeight ε t) (regularizedMomentDerivative ε t r) r := by
  have hb : 0 < ε + r := add_pos hε hr
  have hd := ((hasDerivAt_id r).const_add ε).rpow_const (p := -t / 2) (Or.inl hb.ne')
  have hd' : HasDerivAt (fun x : ℝ => (ε + x) ^ (-t / 2))
      (regularizedMomentDerivative ε t r) r := by
    simpa only [regularizedMomentDerivative, max_eq_right hr.le, one_mul] using hd
  apply hd'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  simp only [regularizedMomentWeight, max_eq_right (show 0 ≤ x from (show 0 < x from hx).le)]

theorem regularizedMomentWeight_sq {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) (t : ℝ) :
    regularizedMomentWeight ε t r ^ 2 = (ε + r) ^ (-t) := by
  have hb : 0 ≤ ε + r := add_nonneg hε.le hr
  rw [regularizedMomentWeight, max_eq_right hr, ← Real.rpow_mul_natCast hb]
  congr 1
  norm_num

theorem regularizedMomentWeight_sq_le {ε r t : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (ht : 0 ≤ t) : regularizedMomentWeight ε t r ^ 2 ≤ r ^ (-t) := by
  rw [regularizedMomentWeight_sq hε hr.le]
  exact Real.rpow_le_rpow_of_exponent_nonpos hr (by linarith) (neg_nonpos.mpr ht)

theorem regularizedMomentDerivative_sq {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) (t : ℝ) :
    regularizedMomentDerivative ε t r ^ 2 =
      t ^ 2 / 4 * ((ε + r) ^ 2)⁻¹ * regularizedMomentWeight ε t r ^ 2 := by
  have hb : 0 < ε + r := add_pos_of_pos_of_nonneg hε hr
  rw [regularizedMomentDerivative, max_eq_right hr, mul_pow,
    ← Real.rpow_mul_natCast hb.le, regularizedMomentWeight_sq hε hr]
  push_cast
  rw [show (-t / 2 - 1) * (2 : ℝ) = -2 + -t by ring,
    Real.rpow_add hb, Real.rpow_neg hb.le 2, Real.rpow_two]
  ring

theorem regularizedMomentDerivative_sq_le {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (t : ℝ) :
    regularizedMomentDerivative ε t r ^ 2 ≤
      t ^ 2 / 4 * (r ^ 2)⁻¹ * regularizedMomentWeight ε t r ^ 2 := by
  have hb : 0 < ε + r := add_pos hε hr
  have hInv := Real.rpow_le_rpow_of_exponent_nonpos (z := (-2 : ℝ))
    hr (by linarith : r ≤ ε + r) (by norm_num)
  simp only [Real.rpow_neg hb.le 2, Real.rpow_neg hr.le 2, Real.rpow_two] at hInv
  rw [regularizedMomentDerivative_sq hε hr.le]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hInv (div_nonneg (sq_nonneg t) (by norm_num))) (sq_nonneg _)

def momentRegularization (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem momentRegularization_positive (n : ℕ) : 0 < momentRegularization n := by
  unfold momentRegularization
  positivity

theorem momentRegularization_tendsto :
    Tendsto momentRegularization atTop (𝓝 (0 : ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem regularizedMomentWeight_sq_tendsto (t : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => regularizedMomentWeight (momentRegularization n) t r ^ 2)
      atTop (𝓝 (r ^ (-t))) := by
  have hbase : Tendsto (fun n => momentRegularization n + r) atTop (𝓝 r) := by
    simpa only [zero_add] using momentRegularization_tendsto.add_const r
  have hp := hbase.rpow_const (Or.inl hr.ne' : r ≠ 0 ∨ 0 ≤ -t)
  convert hp using 1
  ext n
  exact regularizedMomentWeight_sq (momentRegularization_positive n) hr.le t

theorem inverse_six_rpow_identity {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (r ^ 6)⁻¹ * r ^ (-t) = r ^ (-(t + 6)) := by
  rw [show -(t + 6) = (-6 : ℝ) + -t by ring, Real.rpow_add hr,
    Real.rpow_neg hr.le 6]
  norm_num

end UV.WeightedRadialSource

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted moment regularization audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadialSource.regularizedMomentWeight_continuous,
    `UV.WeightedRadialSource.regularizedMomentDerivative_continuous,
    `UV.WeightedRadialSource.regularizedMomentWeight_hasDerivAt,
    `UV.WeightedRadialSource.regularizedMomentWeight_sq,
    `UV.WeightedRadialSource.regularizedMomentWeight_sq_le,
    `UV.WeightedRadialSource.regularizedMomentDerivative_sq,
    `UV.WeightedRadialSource.regularizedMomentDerivative_sq_le,
    `UV.WeightedRadialSource.momentRegularization_positive,
    `UV.WeightedRadialSource.momentRegularization_tendsto,
    `UV.WeightedRadialSource.regularizedMomentWeight_sq_tendsto,
    `UV.WeightedRadialSource.inverse_six_rpow_identity]
  for name in roots do
    unless env.contains name do throwError "Missing weighted moment regularization root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted moment regularization axiom {dependency}"
  Lean.logInfo m!"Weighted moment regularization roots passed: {roots.size}"
  Lean.logInfo m!"Weighted moment regularization namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted moment regularization transitive axioms: {state.axioms.toList}"
