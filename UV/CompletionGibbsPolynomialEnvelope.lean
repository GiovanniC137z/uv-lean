import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Lean.Util.CollectAxioms

/-! Exponential action weighting integrates every fixed polynomial
against an arbitrary nonzero finite reference measure. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology

namespace UV.GibbsPolynomialEnvelope

theorem exponential_polynomial_bound {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    Real.exp (-A) * (1 + A) ^ n ≤ Real.exp 1 * (n.factorial : ℝ) := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hpow : (1 + A) ^ n ≤ Real.exp (1 + A) * (n.factorial : ℝ) :=
    (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (1 + A) (by linarith) n)
  calc
    _ ≤ Real.exp (-A) * (Real.exp (1 + A) * (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp 1 * (n.factorial : ℝ) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring

theorem action_weight_integrable {Ω : Type*} [MeasurableSpace Ω]
    (referenceMeasure : Measure Ω) [IsFiniteMeasure referenceMeasure] {A : Ω → ℝ}
    (hA : Measurable A) (hAn : ∀ x, 0 ≤ A x) :
    Integrable (fun x => Real.exp (-A x)) referenceMeasure := by
  apply (integrable_const (1 : ℝ)).mono' (hA.neg.exp.aestronglyMeasurable)
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hAn x))

theorem action_polynomial_integrable {Ω : Type*} [MeasurableSpace Ω]
    (referenceMeasure : Measure Ω) [IsFiniteMeasure referenceMeasure] {A : Ω → ℝ}
    (hA : Measurable A) (hAn : ∀ x, 0 ≤ A x) (n : ℕ) :
    Integrable (fun x => Real.exp (-A x) * (1 + A x) ^ n) referenceMeasure := by
  apply (integrable_const (Real.exp 1 * (n.factorial : ℝ))).mono'
    ((hA.neg.exp.mul ((measurable_const.add hA).pow_const n)).aestronglyMeasurable)
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (by linarith [hAn x]) _))]
    exact exponential_polynomial_bound (hAn x) n

def actionNormalization {Ω : Type*} [MeasurableSpace Ω] (referenceMeasure : Measure Ω) (A : Ω → ℝ) : ℝ :=
  ∫ x, Real.exp (-A x) ∂referenceMeasure

theorem actionNormalization_positive {Ω : Type*} [MeasurableSpace Ω]
    (referenceMeasure : Measure Ω) [IsFiniteMeasure referenceMeasure] (hreferenceMeasure : referenceMeasure ≠ 0) {A : Ω → ℝ}
    (hA : Measurable A) (hAn : ∀ x, 0 ≤ A x) :
    0 < actionNormalization referenceMeasure A := by
  letI : NeZero referenceMeasure := ⟨hreferenceMeasure⟩
  exact integral_exp_pos (action_weight_integrable referenceMeasure hA hAn)

end UV.GibbsPolynomialEnvelope

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Gibbs polynomial envelope audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.GibbsPolynomialEnvelope.exponential_polynomial_bound,
    `UV.GibbsPolynomialEnvelope.action_weight_integrable,
    `UV.GibbsPolynomialEnvelope.action_polynomial_integrable,
    `UV.GibbsPolynomialEnvelope.actionNormalization_positive]
  for name in roots do
    unless env.contains name do throwError "Missing Gibbs polynomial envelope root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Gibbs polynomial envelope axiom {dependency}"
  Lean.logInfo m!"Gibbs polynomial envelope roots passed: {roots.size}"
  Lean.logInfo m!"Gibbs polynomial envelope namespace audit passed: {names.length}"
  Lean.logInfo m!"Gibbs polynomial envelope transitive axioms: {state.axioms.toList}"
