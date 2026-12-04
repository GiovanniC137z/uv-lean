import UV.ExpandedRoughCurvatureActual
import Lean.Util.CollectAxioms

/-! The actual rough-curvature trace for almost-everywhere measurable readouts.

The measured Fourier coefficients need only be measurable for the completion of
the radial measure. No globally Borel representative of the profile family is
required. The time/radius Tonelli and complex Bochner statements use exactly the
same actual Friedrichs kernels, routing indices and trace definitions as the
original endpoint. This does not derive measurability from the angular L² bound.
-/

noncomputable section
open Real MeasureTheory Set Filter
open UV.ExpandedNormalWord UV.ExpandedPositiveHeatGreen UV.RoughCurvature
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ENNReal BigOperators

namespace UV.RoughCurvatureAE

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private theorem coefficient_coordinate_aemeasurable {n : ℕ}
    (b : Fin (n + 1) → ℝ → AngularProfile)
    (hb : ∀ i ℓ, AEMeasurable (fun r => fourierCoeff (b i r) ℓ) radialMeasure)
    (i : Fin (n + 1)) (ℓ : ℤ) :
    AEMeasurable
      (fun q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
        fourierCoeff (b i (q.2 i)) ℓ)
      ((Measure.pi (fun _ : Fin (n + 1) => collarPositiveMeasure)).prod
        (Measure.pi (fun _ : Fin (n + 1) => radialMeasure))) := by
  exact ((hb i ℓ).comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin (n + 1) => radialMeasure) i)).comp_snd

private theorem heat_arguments_measurable {n : ℕ} (i : Fin (n + 1)) :
    Measurable (fun q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
      (q.1 i, (q.2 i, q.2 (i + 1)))) :=
  ((measurable_pi_apply i).comp measurable_fst).prodMk
    (((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_pi_apply (i + 1)).comp measurable_snd))

/-- Null-measurable radial coefficients suffice for the full positive integrand. -/
theorem rough_radial_heat_integrand_aemeasurable {n : ℕ} (S : NormalWordSpectra)
    (b : Fin (n + 1) → ℝ → AngularProfile)
    (hb : ∀ i ℓ, AEMeasurable (fun r => fourierCoeff (b i r) ℓ) radialMeasure)
    (k : Fin (n + 1) → ℤ) :
    AEMeasurable
      (fun q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
        roughRadialHeatIntegrand S b k q.1 q.2)
      ((Measure.pi (fun _ : Fin (n + 1) => collarPositiveMeasure)).prod
        (Measure.pi (fun _ : Fin (n + 1) => radialMeasure))) := by
  unfold roughRadialHeatIntegrand
  apply AEMeasurable.mul
  · apply Finset.aemeasurable_fun_prod
    intro i _
    have hp : Measurable (fun q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
        (q.2 i) ^ (-2 : ℝ)) := by fun_prop
    exact (hp.aemeasurable.mul
      (coefficient_coordinate_aemeasurable b hb i (k i - k (i + 1))).norm).ennreal_ofReal
  · apply Finset.aemeasurable_fun_prod
    intro i _
    exact (((modeHeatKernel_measurable S (k (i + 1))).comp
      (heat_arguments_measurable i)).ennreal_ofReal).aemeasurable

/-- AE Tonelli preserves the original duration-first order and all angular routes. -/
theorem rough_radial_duration_first_eq_ae {n : ℕ} (S : NormalWordSpectra)
    (b : Fin (n + 1) → ℝ → AngularProfile)
    (hb : ∀ i ℓ, AEMeasurable (fun r => fourierCoeff (b i r) ℓ) radialMeasure) :
    roughRadialDurationFirstCost S b = roughRadialProperCost S b := by
  have hF (k : Fin (n + 1) → ℤ) := rough_radial_heat_integrand_aemeasurable S b hb k
  unfold roughRadialDurationFirstCost
  rw [lintegral_tsum (fun k => (hF k).lintegral_prod_right')]
  calc
    _ = ∑' k : Fin (n + 1) → ℤ,
        ∫⁻ r : Fin (n + 1) → ℝ,
          ∫⁻ u : Fin (n + 1) → ℝ, roughRadialHeatIntegrand S b k u r
            ∂Measure.pi (fun _ : Fin (n + 1) => collarPositiveMeasure)
          ∂Measure.pi (fun _ : Fin (n + 1) => radialMeasure) := by
      apply tsum_congr
      intro k
      exact lintegral_lintegral_swap (hF k)
    _ = ∫⁻ r : Fin (n + 1) → ℝ, ∑' k : Fin (n + 1) → ℤ,
        ∫⁻ u : Fin (n + 1) → ℝ, roughRadialHeatIntegrand S b k u r
          ∂Measure.pi (fun _ : Fin (n + 1) => collarPositiveMeasure)
        ∂Measure.pi (fun _ : Fin (n + 1) => radialMeasure) :=
      (lintegral_tsum (fun k => (hF k).lintegral_prod_left')).symm
    _ = roughRadialProperCost S b := by
      unfold roughRadialProperCost
      apply lintegral_congr_ae
      filter_upwards with r
      apply tsum_congr
      intro k
      unfold roughRadialHeatIntegrand
      exact lintegral_const_mul _ (Finset.measurable_prod _ fun i _ =>
        ((modeHeatKernel_measurable S (k (i + 1))).comp
          (show Measurable (fun u : Fin (n + 1) → ℝ => (u i, (r i, r (i + 1)))) from
            (measurable_pi_apply i).prodMk measurable_const)).ennreal_ofReal)

theorem rough_curvature_duration_first_bound_ae {n : ℕ}
    (b : Fin (n + 2) → ℝ → AngularProfile)
    (hm : ∀ i ℓ, AEMeasurable (fun r => fourierCoeff (b i r) ℓ) radialMeasure)
    (M : Fin (n + 2) → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hb : ∀ i, ∀ᵐ r ∂radialMeasure, fourierCoeff (b i r) 0 = 0 ∧ ‖b i r‖ ≤ M i) :
    roughRadialDurationFirstCost canonicalNormalWordSpectra b ≤
      ENNReal.ofReal (((2 / 3) * sqrt (1 + Real.pi ^ 2 / 12)) ^ (n + 2) * ∏ i, M i) := by
  rw [rough_radial_duration_first_eq_ae canonicalNormalWordSpectra b hm]
  exact rough_curvature_canonical_heat_bound b M hM hb

theorem rough_radial_signed_integrand_aemeasurable {n : ℕ} (S : NormalWordSpectra)
    (b : Fin (n + 1) → ℝ → AngularProfile)
    (hb : ∀ i ℓ, AEMeasurable (fun r => fourierCoeff (b i r) ℓ) radialMeasure)
    (k : Fin (n + 1) → ℤ) :
    AEMeasurable
      (fun q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
        roughRadialSignedIntegrand S b k q.1 q.2)
      ((Measure.pi (fun _ : Fin (n + 1) => collarPositiveMeasure)).prod
        (Measure.pi (fun _ : Fin (n + 1) => radialMeasure))) := by
  unfold roughRadialSignedIntegrand
  apply Finset.aemeasurable_fun_prod
  intro i _
  have hp : Measurable (fun q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
      (q.2 i) ^ (-2 : ℝ)) := by fun_prop
  have hK := (modeHeatKernel_measurable S (k (i + 1))).comp
    (heat_arguments_measurable i)
  exact (((Complex.measurable_ofReal.comp hp).aemeasurable.mul
    (coefficient_coordinate_aemeasurable b hb i (k i - k (i + 1)))).mul
      (Complex.measurable_ofReal.comp hK).aemeasurable)

private theorem radial_coordinates_ae (n : ℕ) :
    ∀ᵐ r : Fin n → ℝ ∂Measure.pi (fun _ : Fin n => radialMeasure),
      ∀ i, r i ∈ Ioo (0 : ℝ) 1 := by
  apply ae_all_iff.mpr
  intro i
  apply Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => radialMeasure) (i := i)
  rw [radial_measure_eq_open]
  exact ae_restrict_mem measurableSet_Ioo

private theorem duration_coordinates_ae (n : ℕ) :
    ∀ᵐ u : Fin n → ℝ ∂Measure.pi (fun _ : Fin n => collarPositiveMeasure),
      ∀ i, 0 < u i := by
  apply ae_all_iff.mpr
  intro i
  exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => collarPositiveMeasure) (i := i)
    (ae_restrict_mem measurableSet_Ioi)

/-- Each signed route is a genuine integrable complex function under the AE hypothesis. -/
theorem rough_radial_signed_integrable_ae {n : ℕ} (S : NormalWordSpectra)
    (b : Fin (n + 1) → ℝ → AngularProfile)
    (hm : ∀ i ℓ, AEMeasurable (fun r => fourierCoeff (b i r) ℓ) radialMeasure)
    (hfinite : roughRadialDurationFirstCost S b < ⊤) (k : Fin (n + 1) → ℤ) :
    Integrable (fun q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
      roughRadialSignedIntegrand S b k q.1 q.2)
      ((Measure.pi (fun _ : Fin (n + 1) => collarPositiveMeasure)).prod
        (Measure.pi (fun _ : Fin (n + 1) => radialMeasure))) := by
  have hF := rough_radial_signed_integrand_aemeasurable S b hm k
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, lintegral_prod _ hF.norm.ennreal_ofReal]
  have heq :
      (∫⁻ u : Fin (n + 1) → ℝ,
        ∫⁻ r : Fin (n + 1) → ℝ, ENNReal.ofReal ‖roughRadialSignedIntegrand S b k u r‖
          ∂Measure.pi (fun _ : Fin (n + 1) => radialMeasure)
        ∂Measure.pi (fun _ : Fin (n + 1) => collarPositiveMeasure)) =
      ∫⁻ u : Fin (n + 1) → ℝ,
        ∫⁻ r : Fin (n + 1) → ℝ, roughRadialHeatIntegrand S b k u r
          ∂Measure.pi (fun _ : Fin (n + 1) => radialMeasure)
        ∂Measure.pi (fun _ : Fin (n + 1) => collarPositiveMeasure) := by
    apply lintegral_congr_ae
    filter_upwards [duration_coordinates_ae (n + 1)] with u hu
    apply lintegral_congr_ae
    filter_upwards [radial_coordinates_ae (n + 1)] with r hr
    exact rough_radial_signed_integrand_norm S b k u r hu hr
  rw [heq]
  apply lt_of_le_of_lt ?_ hfinite
  unfold roughRadialDurationFirstCost
  apply lintegral_mono
  intro u
  exact ENNReal.le_tsum k

/-- The full source-facing conclusion, with completed-radial-measure coefficients. -/
theorem rough_curvature_source_trace_bound_ae {n : ℕ}
    (b : Fin (n + 2) → ℝ → AngularProfile)
    (hm : ∀ i ℓ, AEMeasurable (fun r => fourierCoeff (b i r) ℓ) radialMeasure)
    (M : Fin (n + 2) → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hb : ∀ i, ∀ᵐ r ∂radialMeasure, fourierCoeff (b i r) 0 = 0 ∧ ‖b i r‖ ≤ M i) :
    (∀ k : Fin (n + 2) → ℤ,
      Integrable (fun q : (Fin (n + 2) → ℝ) × (Fin (n + 2) → ℝ) =>
        roughRadialSignedIntegrand canonicalNormalWordSpectra b k q.1 q.2)
        ((Measure.pi (fun _ : Fin (n + 2) => collarPositiveMeasure)).prod
          (Measure.pi (fun _ : Fin (n + 2) => radialMeasure)))) ∧
    roughRadialSignedTraceCost canonicalNormalWordSpectra b ≤
      ENNReal.ofReal (((2 / 3) * sqrt (1 + Real.pi ^ 2 / 12)) ^ (n + 2) * ∏ i, M i) := by
  have hbound := rough_curvature_duration_first_bound_ae b hm M hM hb
  refine ⟨fun k => rough_radial_signed_integrable_ae canonicalNormalWordSpectra b hm
      (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top) k, ?_⟩
  exact (rough_radial_signed_trace_le canonicalNormalWordSpectra b).trans hbound

/-- Changing any coefficient on a radial null set changes none of the signed traces. -/
theorem rough_radial_signed_trace_cost_congr_ae {n : ℕ} (S : NormalWordSpectra)
    (b c : Fin (n + 1) → ℝ → AngularProfile)
    (hbc : ∀ i ℓ, (fun r => fourierCoeff (b i r) ℓ) =ᵐ[radialMeasure]
      (fun r => fourierCoeff (c i r) ℓ)) :
    roughRadialSignedTraceCost S b = roughRadialSignedTraceCost S c := by
  have hR : ∀ᵐ r : Fin (n + 1) → ℝ
      ∂Measure.pi (fun _ : Fin (n + 1) => radialMeasure),
      ∀ i ℓ, fourierCoeff (b i (r i)) ℓ = fourierCoeff (c i (r i)) ℓ := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro ℓ
    exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (n + 1) => radialMeasure)
      (i := i) (hbc i ℓ)
  unfold roughRadialSignedTraceCost
  apply lintegral_congr
  intro u
  apply tsum_congr
  intro k
  congr 2
  apply integral_congr_ae
  filter_upwards [hR] with r hr
  unfold roughRadialSignedIntegrand
  apply Finset.prod_congr rfl
  intro i _
  rw [hr i (k i - k (i + 1))]

end UV.RoughCurvatureAE

/-! The original-file gate includes the new private pullback and AE-domain lemmas. -/
run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the AE rough-curvature proof audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RoughCurvatureAE.rough_radial_heat_integrand_aemeasurable,
    `UV.RoughCurvatureAE.rough_radial_duration_first_eq_ae,
    `UV.RoughCurvatureAE.rough_curvature_duration_first_bound_ae,
    `UV.RoughCurvatureAE.rough_radial_signed_integrand_aemeasurable,
    `UV.RoughCurvatureAE.rough_radial_signed_integrable_ae,
    `UV.RoughCurvatureAE.rough_curvature_source_trace_bound_ae,
    `UV.RoughCurvatureAE.rough_radial_signed_trace_cost_congr_ae
  ]
  for name in roots do
    unless env.contains name do throwError "Missing AE rough-curvature theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RoughCurvatureAE).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRoughCurvatureAEMeasurable"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved AE rough-curvature axiom {name}"
  Lean.logInfo m!"AE rough-curvature public roots: {roots.size}"
  Lean.logInfo m!"AE rough-curvature compiled declarations: {names.length}"
  Lean.logInfo m!"AE rough-curvature transitive axioms: {state.axioms.toList}"
