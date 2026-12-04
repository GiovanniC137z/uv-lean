import UV.CompletionAbsoluteContinuityPrimitive
import UV.CompletionWeightedRadialCurvatureEstimate
import Lean.Util.CollectAxioms

/-!
Adapter from the manuscript's actual regularity class to the finite curvature
action estimates.  The first derivative is represented by its continuous
boundary trace `g`, agreeing with the derivative of `f` in the open interval.
The second derivative is `deriv g`, and local absolute continuity means the
pinned library's epsilon-delta predicate.  Neither a primitive identity nor
the weighted derivative estimate is supplied as a hypothesis.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace UV.WeightedRadialCurvatureSource

/-- The finite-action profile class, allowing the endpoint slope to vary.
The fixed-slope preparation is a subclass obtained by imposing `g 1 = 4`. -/
structure SourceFiniteCurvatureProfile (f g : ℝ → ℝ) : Prop where
  profile_continuous : ContinuousOn f (Icc (0 : ℝ) 1)
  slope_continuous : ContinuousOn g (Icc (0 : ℝ) 1)
  profile_derivative : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g r) r
  profile_zero : f 0 = 0
  slope_zero : g 0 = 0
  profile_one : f 1 = 1
  profile_positive : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r
  slope_locally_ac : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 →
    AbsolutelyContinuousOnInterval g a b
  action_integrable : IntegrableOn (fun r => (deriv g r) ^ 2 / f r) (Icc (0 : ℝ) 1)

variable {f g : ℝ → ℝ} (D : SourceFiniteCurvatureProfile f g)
include D

theorem source_profile_positive {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) : 0 < f r := by
  rcases hr.2.eq_or_lt with hr1 | hr1
  · rw [hr1, D.profile_one]
    exact zero_lt_one
  · exact D.profile_positive r ⟨hr.1, hr1⟩

theorem source_profile_positive_ae :
    ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) 1), 0 < f r := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(countable_singleton (0 : ℝ)).ae_notMem (volume : Measure ℝ)] with r hr hmem
  have hr0 : r ≠ 0 := hr
  exact (source_profile_positive D) ⟨lt_of_le_of_ne hmem.1 hr0.symm, hmem.2⟩

/-- Finite weighted action first establishes integrability of the actual
second derivative, before the AC primitive theorem is invoked. -/
theorem source_acceleration_integrable : IntegrableOn (deriv g) (Icc (0 : ℝ) 1) :=
  (UV.WeightedRadialCurvature.weighted_curvature_cauchy
    D.profile_continuous.integrableOn_Icc
    (aestronglyMeasurable_deriv g (volume.restrict (Icc (0 : ℝ) 1)))
    (source_profile_positive_ae D) D.action_integrable).1

/-- The local primitive identity is derived from literal local AC and the
already established acceleration integrability. -/
theorem source_local_acceleration_primitive (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) : (∫ r in a..b, deriv g r) = g b - g a := by
  have hsub : uIcc a b ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le hab]
    exact Icc_subset_Icc ha.le hb.le
  exact UV.AbsoluteContinuity.integral_deriv_eq_sub_of_ac
    (D.slope_locally_ac a b ha hab hb)
    ((source_acceleration_integrable D).mono_set hsub).intervalIntegrable

/-- The frozen integral-data estimate package is now constructed from the
original regularity assumptions and the actual derivatives. -/
def toIntegralData : UV.WeightedRadialCurvature.CurvatureIntegralData f g (deriv g) where
  profile_continuous := D.profile_continuous
  slope_continuous := D.slope_continuous
  profile_zero := D.profile_zero
  slope_zero := D.slope_zero
  profile_derivative := D.profile_derivative
  acceleration_measurable := measurable_deriv g
  profile_positive := fun _ hr => (source_profile_positive D) hr
  action_integrable := D.action_integrable
  local_acceleration_primitive := (source_local_acceleration_primitive D)

/-- Exact polynomial profile and slope bounds in the original finite-action
class; the normalization also proves the total action is strictly positive. -/
theorem source_finite_action_bounds {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    f r ≤ UV.WeightedRadialCurvature.curvatureAction f (deriv g) 1 * r ^ 3 ∧
    |g r| ≤ UV.WeightedRadialCurvature.curvatureAction f (deriv g) 1 * r ^ 2 ∧
    |g r| ≤ UV.WeightedRadialCurvature.curvatureAction f (deriv g) 1 ∧
    0 < UV.WeightedRadialCurvature.curvatureAction f (deriv g) 1 := by
  have h := UV.WeightedRadialCurvature.total_curvature_profile_bounds (toIntegralData D) hr
  exact ⟨h.1, h.2, UV.WeightedRadialCurvature.slope_le_total_curvature_action (toIntegralData D) hr,
    UV.WeightedRadialCurvature.total_curvature_action_positive (toIntegralData D) D.profile_one⟩

/-- Both singular endpoint terms in the manuscript's square-completion
identity vanish, using the local action tending to zero. -/
theorem source_tip_quotients :
    Tendsto (fun r => f r / r ^ 3) (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 0) ∧
    Tendsto (fun r => |g r| / r ^ 2) (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 0) :=
  ⟨UV.WeightedRadialCurvature.profile_cubic_quotient_tip_tendsto (toIntegralData D),
    UV.WeightedRadialCurvature.slope_quadratic_quotient_tip_tendsto (toIntegralData D)⟩

end UV.WeightedRadialCurvatureSource

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the original-profile curvature audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadialCurvatureSource.source_profile_positive,
    `UV.WeightedRadialCurvatureSource.source_profile_positive_ae,
    `UV.WeightedRadialCurvatureSource.source_acceleration_integrable,
    `UV.WeightedRadialCurvatureSource.source_local_acceleration_primitive,
    `UV.WeightedRadialCurvatureSource.toIntegralData,
    `UV.WeightedRadialCurvatureSource.source_finite_action_bounds,
    `UV.WeightedRadialCurvatureSource.source_tip_quotients]
  for name in roots do
    unless env.contains name do throwError "Missing original-profile curvature root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.WeightedRadialCurvatureSource).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionWeightedRadialCurvatureAC"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved original-profile curvature axiom {name}"
  Lean.logInfo m!"Original-profile curvature roots: {roots.size}"
  Lean.logInfo m!"Original-profile curvature namespace declarations: {names.length}"
  Lean.logInfo m!"Original-profile curvature transitive axioms: {state.axioms.toList}"
