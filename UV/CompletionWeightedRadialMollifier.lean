import UV.CompletionWeightedRadialCutoff
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Lean.Util.CollectAxioms

/-! Concrete compact mollifiers for the original C1 profile class.
Both the function and its first derivative are approximated. The
support stays in a fixed interior interval, and the global bounds are
inherited from the function and derivative before mollification.
-/

noncomputable section
open MeasureTheory Set Real Filter Function ContinuousLinearMap
open scoped Topology ContDiff Convolution Pointwise

namespace UV.WeightedRadial

def radialMollifier (δ : ℝ) (hδ : 0 < δ) (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (δ / ((n : ℝ) + 1)) / 2
  rOut := δ / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

theorem radialMollifier_radius_le (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    (radialMollifier δ hδ n).rOut ≤ δ := by
  change δ / ((n : ℝ) + 1) ≤ δ
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
  nlinarith [mul_nonneg hδ.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem radialMollifier_radius_tendsto (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => (radialMollifier δ hδ n).rOut) atTop (𝓝 (0 : ℝ)) := by
  simpa only [radialMollifier, mul_zero, mul_one_div] using
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ

def radialMollify (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (u : ℝ → ℝ) : ℝ → ℝ :=
  ((radialMollifier δ hδ n).normed volume) ⋆[lsmul ℝ ℝ, volume] u

theorem radialMollify_smooth (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (u : ℝ → ℝ) (hu : Continuous u) : ContDiff ℝ ∞ (radialMollify δ hδ n u) :=
  (radialMollifier δ hδ n).hasCompactSupport_normed.contDiff_convolution_left
    (lsmul ℝ ℝ) (radialMollifier δ hδ n).contDiff_normed hu.locallyIntegrable

theorem radialMollify_deriv (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u) (r : ℝ) :
    deriv (radialMollify δ hδ n u) r = radialMollify δ hδ n (deriv u) r :=
  (HasCompactSupport.hasDerivAt_convolution_right (lsmul ℝ ℝ)
    (radialMollifier δ hδ n).integrable_normed.locallyIntegrable hs hu r).deriv

theorem radialMollify_tendsto (δ : ℝ) (hδ : 0 < δ) (u : ℝ → ℝ)
    (hu : Continuous u) (r : ℝ) :
    Tendsto (fun n => radialMollify δ hδ n u r) atTop (𝓝 (u r)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous
    (radialMollifier_radius_tendsto δ hδ) hu r

theorem radialMollify_deriv_tendsto (δ : ℝ) (hδ : 0 < δ) (u : ℝ → ℝ)
    (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u) (r : ℝ) :
    Tendsto (fun n => deriv (radialMollify δ hδ n u) r) atTop (𝓝 (deriv u r)) := by
  simp only [radialMollify_deriv δ hδ _ u hu hs]
  exact radialMollify_tendsto δ hδ (deriv u) (hu.continuous_deriv le_rfl) r

theorem normalized_convolution_bound (φ : ContDiffBump (0 : ℝ)) (u : ℝ → ℝ)
    {C : ℝ} (hC : ∀ x, |u x| ≤ C) (r : ℝ) :
    |((φ.normed volume) ⋆[lsmul ℝ ℝ, volume] u) r| ≤ C := by
  rw [convolution_def]
  have h := norm_integral_le_of_norm_le (f := fun t : ℝ => (lsmul ℝ ℝ (φ.normed volume t)) (u (r-t))) (φ.integrable_normed.mul_const C)
    (ae_of_all _ fun s => by
      simp only [lsmul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (φ.nonneg_normed s)]
      exact mul_le_mul_of_nonneg_left (hC (r - s)) (φ.nonneg_normed s))
  simpa only [integral_mul_const, φ.integral_normed, one_mul, Real.norm_eq_abs] using h

theorem radialMollify_bound (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (u : ℝ → ℝ)
    {C : ℝ} (hC : ∀ x, |u x| ≤ C) (r : ℝ) : |radialMollify δ hδ n u r| ≤ C :=
  normalized_convolution_bound (radialMollifier δ hδ n) u hC r

theorem radialMollify_deriv_bound (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (u : ℝ → ℝ)
    (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u)
    {C : ℝ} (hC : ∀ x, |deriv u x| ≤ C) (r : ℝ) :
    |deriv (radialMollify δ hδ n u) r| ≤ C := by
  rw [radialMollify_deriv δ hδ n u hu hs r]
  exact radialMollify_bound δ hδ n (deriv u) hC r

theorem radialMollify_tsupport (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (u : ℝ → ℝ)
    {a b : ℝ} (hs : tsupport u ⊆ Icc a b) :
    tsupport (radialMollify δ hδ n u) ⊆ Icc (a - δ) (b + δ) := by
  apply closure_minimal _ isClosed_Icc
  intro r hr
  obtain ⟨x, hx, y, hy, rfl⟩ := support_convolution_subset_swap (lsmul ℝ ℝ) hr
  have hxu := hs (subset_closure hx)
  rw [(radialMollifier δ hδ n).support_normed_eq] at hy
  have hyabs : |y| < (radialMollifier δ hδ n).rOut := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hy
  have hyδ := hyabs.trans_le (radialMollifier_radius_le δ hδ n)
  have hys := abs_lt.mp hyδ
  change a - δ ≤ x + y ∧ x + y ≤ b + δ
  constructor <;> linarith [hxu.1, hxu.2, hys.1, hys.2]

/-- The smoothing scale is chosen strictly inside the source interval. -/
theorem radialMollify_is_original_test (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (u : ℝ → ℝ) (hu : Continuous u) {a b : ℝ}
    (ha : 0 < a - δ) (hb : b + δ < 1) (hs : tsupport u ⊆ Icc a b) :
    ContDiff ℝ ∞ (radialMollify δ hδ n u) ∧
      tsupport (radialMollify δ hδ n u) ⊆ Ioo (0 : ℝ) 1 := by
  refine ⟨radialMollify_smooth δ hδ n u hu, ?_⟩
  intro r hr
  have h := radialMollify_tsupport δ hδ n u hs hr
  exact ⟨ha.trans_le h.1, h.2.trans_lt hb⟩

end UV.WeightedRadial

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted mollifier audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadial.radialMollifier_radius_le,
    `UV.WeightedRadial.radialMollifier_radius_tendsto,
    `UV.WeightedRadial.radialMollify_smooth,
    `UV.WeightedRadial.radialMollify_deriv,
    `UV.WeightedRadial.radialMollify_tendsto,
    `UV.WeightedRadial.radialMollify_deriv_tendsto,
    `UV.WeightedRadial.normalized_convolution_bound,
    `UV.WeightedRadial.radialMollify_bound,
    `UV.WeightedRadial.radialMollify_deriv_bound,
    `UV.WeightedRadial.radialMollify_tsupport,
    `UV.WeightedRadial.radialMollify_is_original_test]
  for name in roots do
    unless env.contains name do throwError "Missing weighted mollifier root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted mollifier axiom {dependency}"
  Lean.logInfo m!"Weighted mollifier roots passed: {roots.size}"
  Lean.logInfo m!"Weighted mollifier namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted mollifier transitive axioms: {state.axioms.toList}"
