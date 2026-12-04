import UV.CompletionWeightedRadialFormCore
import UV.CompletionWeightedRadialCurvatureAC
import Lean.Util.CollectAxioms

/-! The weighted Friedrichs construction for the literal source profile class.

The profile is extended by endpoint clamping only for global function
APIs. Every on-interval clock, kernel, weighted norm and energy retains
its original value. The spectral data are obtained from the constructed
compact Green operator, and all tip bounds follow from finite action.
-/

noncomputable section
open MeasureTheory Set Real Filter
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.WeightedRadial
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.ExpandedRadialOperator (radialTests)
open scoped Topology ContDiff InnerProductSpace

namespace UV.WeightedRadialSource

def action (f g : ℝ → ℝ) : ℝ := UV.WeightedRadialCurvature.curvatureAction f (deriv g) 1

variable {f g : ℝ → ℝ} (D : SourceFiniteCurvatureProfile f g)
include D

theorem action_positive : 0 < action f g :=
  UV.WeightedRadialCurvature.total_curvature_action_positive (UV.WeightedRadialCurvatureSource.toIntegralData D) D.profile_one

theorem extension_continuous : Continuous (profileExtension f) :=
  profileExtension_continuous f D.profile_continuous

theorem extension_positive : ∀ r : ℝ, 0 < r → 0 < profileExtension f r :=
  profileExtension_positive f (fun _ hr => (UV.WeightedRadialCurvatureSource.source_profile_positive D) hr)

theorem source_C1_interior : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun r hr => (D.profile_derivative r hr).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  apply contDiffOn_zero.mpr
  exact (D.slope_continuous.mono Ioo_subset_Icc_self).congr
    fun r hr => (D.profile_derivative r hr).deriv

theorem extension_C1_interior : ContDiffOn ℝ 1 (profileExtension f) (Ioo (0 : ℝ) 1) :=
  (source_C1_interior D).congr fun _ hr => profileExtension_eq f ⟨hr.1.le, hr.2.le⟩

theorem extension_cubic_bound (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
    profileExtension f r ≤ action f g * r ^ 3 := by
  rw [profileExtension_eq f ⟨hr.1.le, hr.2⟩]
  exact ((UV.WeightedRadialCurvatureSource.source_finite_action_bounds D) ⟨hr.1.le, hr.2⟩).1

theorem extension_action_bound (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
    profileExtension f r ≤ action f g := by
  calc
    _ ≤ action f g * r ^ 3 := (extension_cubic_bound D) r hr
    _ ≤ action f g := mul_le_of_le_one_right (action_positive D).le
      (pow_le_one₀ hr.1.le hr.2)

theorem extension_clock_tip :
    Tendsto (profileClock (profileExtension f)) (𝓝[>] (0 : ℝ)) atTop :=
  profileClock_tip_tendsto _ (extension_continuous D) (extension_positive D)
    (action_positive D) (extension_cubic_bound D)

omit D in
theorem extension_clock_preserved (f : ℝ → ℝ) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    profileClock (profileExtension f) r = profileClock f r := by
  simp only [profileClock, if_pos hr.1]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hr.2] at hs
  exact congrArg Inv.inv (profileExtension_eq f ⟨hr.1.le.trans hs.1, hs.2⟩)

omit D in
theorem extension_kernel_preserved (f : ℝ → ℝ) (c r s : ℝ) :
    weightedGreen (profileExtension f) c r s = weightedGreen f c r s := by
  unfold weightedGreen
  split_ifs with h
  · rw [profileExtension_eq f ⟨h.1.1.le, h.1.2⟩,
      profileExtension_eq f ⟨h.2.1.le, h.2.2⟩,
      extension_clock_preserved f h.1, extension_clock_preserved f h.2]
  · rfl

omit D in
theorem extension_energy_preserved (f : ℝ → ℝ) (c : ℝ) (ψ : ℝ → ℝ) :
    weightedEnergy (profileExtension f) c ψ = weightedEnergy f c ψ := by
  unfold weightedEnergy
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  simp only [weightedEnergyDensity, profileExtension_eq f ⟨hr.1.le, hr.2⟩]

theorem extension_norm_preserved (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    ‖weightedStateVector (profileExtension f) (extension_continuous D) ψ hψ‖ ^ 2 =
      ∫ r, f r * (ψ r) ^ 2 ∂radialMeasure := by
  rw [weighted_representative_norm_sq _ ψ (extension_positive D) _
    (weightedStateVector_coe _ (extension_continuous D) ψ hψ)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [profileExtension_eq f ⟨hr.1.le, hr.2⟩]

def green (c : ℝ) (hc : 0 < c) : RealRadialL2 →L[ℝ] RealRadialL2 :=
  weightedGreenOperator _ (extension_continuous D) (extension_positive D) hc
    (action_positive D).le (extension_action_bound D)

def radialOperator (c : ℝ) (hc : 0 < c) : RealRadialL2 →ₗ.[ℝ] RealRadialL2 :=
  weightedRadialOperator _ (extension_continuous D) (extension_C1_interior D) (extension_positive D) hc
    (action_positive D).le (extension_action_bound D)

/-- All spectral data below are constructed from the literal kernel;
none are an additional premise on the source profile. -/
theorem source_friedrichs_realization (c : ℝ) (hc : 0 < c) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ),
      (∀ i, (green D) c hc (b i) = e i • b i) ∧ (∀ i, 0 < e i) ∧
      (UV.PositiveInverseForm.testPairs b e
        (weightedTestEmbedding (profileExtension f) (extension_continuous D))).topologicalClosure =
          UV.PositiveInverseForm.formGraph b e ∧
      (∀ ψ : radialTests, ∃ w : RealRadialL2,
        (weightedTestEmbedding (profileExtension f) (extension_continuous D) ψ, w) ∈
          UV.PositiveInverseForm.formGraph b e ∧ ‖w‖ ^ 2 = weightedEnergy f c ψ) ∧
      ∀ u q : RealRadialL2,
        (∃ w : RealRadialL2, (u, w) ∈ UV.PositiveInverseForm.formGraph b e ∧
          ∀ x z : RealRadialL2, (x, z) ∈ UV.PositiveInverseForm.formGraph b e →
            ⟪w, z⟫_ℝ = ⟪q, x⟫_ℝ) ↔ u = (green D) c hc q := by
  obtain ⟨ι, b, e, hEig⟩ := weightedGreen_eigenbasis _ (extension_continuous D)
    (extension_positive D) hc (action_positive D).le (extension_action_bound D)
  have he (i : ι) : 0 < e i := weightedGreen_eigenvalue_pos _ (extension_continuous D)
    (extension_C1_interior D) (extension_positive D) hc (action_positive D).le
    (extension_action_bound D) (extension_clock_tip D) (b.orthonormal.ne_zero i) (hEig i)
  refine ⟨ι, b, e, hEig, he, ?_, ?_, ?_⟩
  · exact weighted_friedrichs_form_closure _ (extension_continuous D) (extension_C1_interior D)
      (extension_positive D) hc (action_positive D).le (extension_action_bound D) (extension_clock_tip D)
      (action_positive D).le (fun r hr => (extension_cubic_bound D) r ⟨hr.1, hr.2.le⟩) b e hEig
  · intro ψ
    obtain ⟨w, hw, hnorm⟩ := weighted_test_form_lift _ (extension_continuous D)
      (extension_C1_interior D) (extension_positive D) hc (action_positive D).le
      (extension_action_bound D) (extension_clock_tip D) b e hEig ψ
    exact ⟨w, hw, hnorm.trans (extension_energy_preserved f c ψ)⟩
  · intro u q
    exact weighted_closed_form_representation _ (extension_continuous D) (extension_C1_interior D)
      (extension_positive D) hc (action_positive D).le (extension_action_bound D) (extension_clock_tip D)
      b e hEig u q

theorem source_operator_selfAdjoint (c : ℝ) (hc : 0 < c) :
    IsSelfAdjoint ((radialOperator D) c hc) :=
  weightedRadialOperator_selfAdjoint _ (extension_continuous D) (extension_C1_interior D)
    (extension_positive D) hc (action_positive D).le (extension_action_bound D)

theorem source_operator_ground_state (c : ℝ) (hc : 0 < c) :
    ∃ E : ℝ, 0 < E ∧ ∃ u : ((radialOperator D) c hc).domain,
      ‖(u : RealRadialL2)‖ = 1 ∧ (radialOperator D) c hc u = E • (u : RealRadialL2) ∧
      ∀ v : ((radialOperator D) c hc).domain,
        E * ‖(v : RealRadialL2)‖ ^ 2 ≤ ⟪(radialOperator D) c hc v, (v : RealRadialL2)⟫_ℝ :=
  weightedRadialOperator_ground_state _ (extension_continuous D) (extension_C1_interior D)
    (extension_positive D) hc (action_positive D).le (extension_action_bound D) (extension_clock_tip D)

end UV.WeightedRadialSource

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Original weighted radial source audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadialSource.action_positive,
    `UV.WeightedRadialSource.extension_continuous,
    `UV.WeightedRadialSource.extension_positive,
    `UV.WeightedRadialSource.source_C1_interior,
    `UV.WeightedRadialSource.extension_C1_interior,
    `UV.WeightedRadialSource.extension_cubic_bound,
    `UV.WeightedRadialSource.extension_action_bound,
    `UV.WeightedRadialSource.extension_clock_tip,
    `UV.WeightedRadialSource.extension_clock_preserved,
    `UV.WeightedRadialSource.extension_kernel_preserved,
    `UV.WeightedRadialSource.extension_energy_preserved,
    `UV.WeightedRadialSource.extension_norm_preserved,
    `UV.WeightedRadialSource.source_friedrichs_realization,
    `UV.WeightedRadialSource.source_operator_selfAdjoint,
    `UV.WeightedRadialSource.source_operator_ground_state]
  for name in roots do
    unless env.contains name do throwError "Missing original weighted radial source root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved original weighted radial source axiom {dependency}"
  Lean.logInfo m!"Original weighted radial source roots passed: {roots.size}"
  Lean.logInfo m!"Original weighted radial source namespace audit passed: {names.length}"
  Lean.logInfo m!"Original weighted radial source transitive axioms: {state.axioms.toList}"
