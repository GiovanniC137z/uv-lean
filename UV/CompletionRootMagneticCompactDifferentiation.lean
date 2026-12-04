import UV.CompletionRootMagneticCoreRepresentatives
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation of the actual compact-momentum core integral.
The dominating function is constructed from a continuous derivative on
a compact parameter interval times the fixed compact momentum support.
No interchange of differentiation and integration is assumed.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology

namespace UV.RootMagneticCompactDifferentiation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (μ : Measure V) [IsFiniteMeasureOnCompacts μ]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem hasCompactSupport_of_fixed_support {F : V → ℂ} {K : Set V}
    (hK : IsCompact K) (hF : ∀ k ∉ K, F k = 0) : HasCompactSupport F := by
  apply hK.of_isClosed_subset (isClosed_tsupport F)
  apply closure_minimal _ hK.isClosed
  intro k hk
  by_contra h
  exact hk (hF k h)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- A jointly continuous family and derivative, with a fixed compact
momentum support, may be differentiated under the actual integral. -/
theorem hasDerivAt_compact_integral (F F' : ℝ → V → ℂ) (K : Set V)
    (hK : IsCompact K) (hF : Continuous F.uncurry) (hF' : Continuous F'.uncurry)
    (hSupport : ∀ x k, k ∉ K → F x k = 0)
    (hSupport' : ∀ x k, k ∉ K → F' x k = 0)
    (hDeriv : ∀ x k, HasDerivAt (fun s => F s k) (F' x k) x) (x₀ : ℝ) :
    HasDerivAt (fun x => ∫ k, F x k ∂μ) (∫ k, F' x₀ k ∂μ) x₀ := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x₀ (1 : ℝ)).prod hK).exists_bound_of_continuousOn
    hF'.continuousOn
  let B : V → ℝ := K.indicator (fun _ => max C 0)
  have hInt : Integrable (F x₀) μ :=
    (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_fixed_support hK (hSupport x₀))
  have hBound : Integrable B μ :=
    (integrableOn_const hK.measure_ne_top).integrable_indicator hK.measurableSet
  have hMeas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ :=
    Eventually.of_forall fun _ =>
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hMeas' : AEStronglyMeasurable (F' x₀) μ :=
    (hF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (by norm_num : (0 : ℝ) < 1) hMeas hInt hMeas' ?_ hBound ?_).2
  · filter_upwards with k
    intro x hx
    by_cases hk : k ∈ K
    · rw [show B k = max C 0 from indicator_of_mem hk _]
      exact (hC (x, k) ⟨ball_subset_closedBall hx, hk⟩).trans (le_max_left _ _)
    · rw [hSupport' x k hk, norm_zero, show B k = 0 from indicator_of_notMem hk _]
  · filter_upwards with k
    intro x _
    exact hDeriv x k

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem deriv_compact_integral (F F' : ℝ → V → ℂ) (K : Set V)
    (hK : IsCompact K) (hF : Continuous F.uncurry) (hF' : Continuous F'.uncurry)
    (hSupport : ∀ x k, k ∉ K → F x k = 0)
    (hSupport' : ∀ x k, k ∉ K → F' x k = 0)
    (hDeriv : ∀ x k, HasDerivAt (fun s => F s k) (F' x k) x) (x₀ : ℝ) :
    deriv (fun x => ∫ k, F x k ∂μ) x₀ = ∫ k, F' x₀ k ∂μ :=
  (hasDerivAt_compact_integral μ F F' K hK hF hF' hSupport hSupport' hDeriv x₀).deriv

end UV.RootMagneticCompactDifferentiation

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the compact-momentum differentiation audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticCompactDifferentiation.hasDerivAt_compact_integral,
    `UV.RootMagneticCompactDifferentiation.deriv_compact_integral
  ]
  for name in roots do
    unless env.contains name do throwError "Missing compact-momentum differentiation theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticCompactDifferentiation).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticCompactDifferentiation"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved compact-momentum differentiation axiom {name}"
  Lean.logInfo m!"Compact-momentum differentiation public roots: {roots.size}"
  Lean.logInfo m!"Compact-momentum differentiation compiled declarations: {names.length}"
  Lean.logInfo m!"Compact-momentum differentiation transitive axioms: {state.axioms.toList}"
