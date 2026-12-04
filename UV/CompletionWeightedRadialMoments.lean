import UV.CompletionWeightedRadialMomentWeights
import Lean.Util.CollectAxioms

/-! The manuscript's inverse-moment boost, including existence of the
boosted moment.  It follows from the literal weighted ground-state
identity and bounded regularizations, with Fatou proving integrability. -/

noncomputable section
open MeasureTheory Set Real Filter
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open scoped Topology

namespace UV.WeightedRadialSource

theorem source_inverse_moment_zero_integrable {f g : ℝ → ℝ}
    (D : SourceFiniteCurvatureProfile f g) {c : ℝ} (S : RadialGroundState f c) :
    Integrable (inverseMomentDensity f S.state 0) radialMeasure := by
  have h : Integrable (fun r => f r * S.state r ^ 2) radialMeasure :=
    (D.profile_continuous.mul (S.state_continuous.pow 2).continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  change Integrable (fun r => r ^ (-(0 : ℝ)) * (f r * S.state r ^ 2)) radialMeasure
  simpa only [neg_zero, Real.rpow_zero, one_mul] using h

theorem source_inverse_moment_boost {f g : ℝ → ℝ}
    (D : SourceFiniteCurvatureProfile f g) {c : ℝ} (hc : 0 < c)
    (S : RadialGroundState f c) {t : ℝ} (ht : 0 ≤ t)
    (hMt : Integrable (inverseMomentDensity f S.state t) radialMeasure) :
    Integrable (inverseMomentDensity f S.state (t + 6)) radialMeasure ∧
      inverseMoment f S.state (t + 6) ≤
        2 * (c / action f g)⁻¹ ^ 2 *
          (S.energy + t ^ 3 / (c / action f g)) * inverseMoment f S.state t := by
  let C := 2 * (c / action f g)⁻¹ ^ 2 *
    (S.energy + t ^ 3 / (c / action f g)) * inverseMoment f S.state t
  let u := fun (n : ℕ) (r : ℝ) =>
    (r ^ 6)⁻¹ * regularizedMomentWeight (momentRegularization n) t r ^ 2 *
      (f r * S.state r ^ 2)
  have hB : 0 < c / action f g := div_pos hc (UV.WeightedRadialSource.action_positive D)
  have hC : 0 ≤ C := by
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (add_nonneg S.energy_positive.le (div_nonneg (pow_nonneg ht _) hB.le)))
      (inverseMoment_nonnegative D S t)
  have hstep (n : ℕ) : Integrable (u n) radialMeasure ∧ (∫ r, u n r ∂radialMeasure) ≤ C := by
    exact bounded_multiplier_inverse_six_bound D hc S ht hMt
      (regularizedMomentWeight (momentRegularization n) t)
      (regularizedMomentDerivative (momentRegularization n) t)
      (regularizedMomentWeight_continuous (momentRegularization_positive n) t)
      (regularizedMomentDerivative_continuous (momentRegularization_positive n) t)
      (fun r hr => regularizedMomentWeight_hasDerivAt (momentRegularization_positive n) t hr.1)
      (fun r hr => regularizedMomentWeight_sq_le (momentRegularization_positive n) hr.1 ht)
      (fun r hr => regularizedMomentDerivative_sq_le (momentRegularization_positive n) hr.1 t)
  have hun (n : ℕ) : 0 ≤ᵐ[radialMeasure] u n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hfr := ((UV.WeightedRadialCurvatureSource.source_profile_positive D) hr).le
    dsimp [u]
    positivity
  have hlim : ∀ᵐ r ∂radialMeasure,
      Tendsto (fun n => u n r) atTop (𝓝 (inverseMomentDensity f S.state (t + 6) r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hw := regularizedMomentWeight_sq_tendsto t hr.1
    have h := ((tendsto_const_nhds (x := (r ^ 6)⁻¹)).mul hw).mul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => f r * S.state r ^ 2) atTop
        (𝓝 (f r * S.state r ^ 2)))
    simpa only [u, inverseMomentDensity, inverse_six_rpow_identity hr.1 t] using h
  exact UV.NonnegativeFatou.integrable_limit_of_bounded_integrals hC
    (fun n => (hstep n).1) hun (fun n => (hstep n).2)
    (inverseMomentDensity_measurable D S (t + 6))
    (inverseMomentDensity_nonnegative D S (t + 6)) hlim

end UV.WeightedRadialSource

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted inverse moment audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadialSource.source_inverse_moment_zero_integrable,
    `UV.WeightedRadialSource.source_inverse_moment_boost]
  for name in roots do
    unless env.contains name do throwError "Missing weighted inverse moment root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted inverse moment axiom {dependency}"
  Lean.logInfo m!"Weighted inverse moment roots passed: {roots.size}"
  Lean.logInfo m!"Weighted inverse moment namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted inverse moment transitive axioms: {state.axioms.toList}"
