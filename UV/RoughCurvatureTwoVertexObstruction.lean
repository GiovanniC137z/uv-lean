import UV.RoughCurvatureRadialReadout
import UV.CompletionRoughCurvatureAEMeasurable
import UV.ChargedPositiveLowest

/-! A two-insertion word detects radial nonmeasurability even after all angular
routes are summed. The single selected signed heat route also fails ordinary
integrability. -/
noncomputable section
open Real MeasureTheory Set Filter
open UV.ExpandedNormalWord UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ENNReal
namespace UV.RoughCurvature

open private pairedAngularHarmonic_coeff pairedAngularHarmonic_norm_sq from UV.RoughCurvatureRadialReadout
open private rough_radial_coordinates_ae rough_duration_coordinates_ae from UV.ExpandedRoughCurvatureActual

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local instance : IsProbabilityMeasure radialMeasure := ⟨by simp [radialMeasure, Real.volume_Ioc]⟩

open Classical in
private def profilePair (V : Set ℝ) (i : Fin 2) (r : ℝ) : AngularProfile :=
  if i = 0 ∧ r ∉ V then pairedAngularHarmonic 2 else pairedAngularHarmonic 1

private def witnessRoute : Fin 2 → ℤ := ![2, 1]

private abbrev weight (V : Set ℝ) (r : Fin 2 → ℝ) (k : Fin 2 → ℤ) :=
  radialCyclicWeight r (fun i => fourierCoeff (profilePair V i (r i))) k

private theorem profilePair_bounds (V : Set ℝ) (i : Fin 2) (r : ℝ) :
    fourierCoeff (profilePair V i r) 0 = 0 ∧ ‖profilePair V i r‖ ^ 2 = 2 := by
  unfold profilePair
  split
  · exact ⟨by norm_num [pairedAngularHarmonic_coeff], pairedAngularHarmonic_norm_sq (by decide)⟩
  · exact ⟨by norm_num [pairedAngularHarmonic_coeff], pairedAngularHarmonic_norm_sq (by decide)⟩

private theorem weight_vanishes {V : Set ℝ} {r : Fin 2 → ℝ} (hr : r 0 ∉ V)
    (k : Fin 2 → ℤ) : weight V r k = 0 := by
  classical
  unfold weight radialCyclicWeight
  rw [Fin.prod_univ_two]
  have h01 : (0 : Fin 2) + 1 = 1 := rfl
  have h10 : (1 : Fin 2) + 1 = 0 := rfl
  by_cases h : k 0 - k 1 = 2 ∨ k 0 - k 1 = -2
  · have h₁ : k 1 - k 0 ≠ 1 := by omega
    have h₂ : k 1 - k 0 ≠ -1 := by omega
    simp [h10, profilePair, pairedAngularHarmonic_coeff, h₁, h₂]
  · push_neg at h
    simp [h01, profilePair, hr, pairedAngularHarmonic_coeff, h.1, h.2]

private theorem picked_weight_support (V : Set ℝ) (r : Fin 2 → ℝ)
    (hr : ∀ i, r i ∈ Ioo (0 : ℝ) 1) :
    0 < ENNReal.ofReal (weight V r witnessRoute) ↔ r 0 ∈ V := by
  classical
  by_cases h : r 0 ∈ V
  · refine iff_of_true ?_ h
    apply ENNReal.ofReal_pos.mpr
    have hg (j : ℤ) (hj : j ≠ 0) (i l : Fin 2) : 0 < modeRadialGreen j (r i) (r l) := by
      have hc : 0 < |(j : ℝ)| / 3 := by positivity
      simpa only [modeRadialGreen, if_neg hj, UV.CollarEigenmode.collarGreenKernel,
        if_pos (And.intro (show r i ∈ Ioc (0 : ℝ) 1 from ⟨(hr i).1,(hr i).2.le⟩)
          (show r l ∈ Ioc (0 : ℝ) 1 from ⟨(hr l).1,(hr l).2.le⟩))] using
        UV.CollarEigenmode.green_strict hc (hr i) (hr l)
    have g₁ := hg 1 (by decide) 0 1
    have g₂ := hg 2 (by decide) 1 0
    have rp (i : Fin 2) : 0 < r i ^ (-2 : ℝ) := Real.rpow_pos_of_pos (hr i).1 _
    unfold weight radialCyclicWeight
    rw [Fin.prod_univ_two]
    change 0 < (r 0 ^ (-2 : ℝ) * ‖fourierCoeff (profilePair V 0 (r 0)) (2-1)‖ *
      modeRadialGreen 1 (r 0) (r 1)) * (r 1 ^ (-2 : ℝ) *
      ‖fourierCoeff (profilePair V 1 (r 1)) (1-2)‖ * modeRadialGreen 2 (r 1) (r 0))
    norm_num [profilePair, h, pairedAngularHarmonic_coeff]
    simpa using mul_pos (mul_pos (rp 0) g₁) (mul_pos (rp 1) g₂)
  · simp [weight_vanishes h, h]

private theorem summed_weight_support (V : Set ℝ) (r : Fin 2 → ℝ)
    (hr : ∀ i, r i ∈ Ioo (0 : ℝ) 1) :
    0 < ∑' k : Fin 2 → ℤ, ENNReal.ofReal (weight V r k) ↔ r 0 ∈ V := by
  by_cases h : r 0 ∈ V
  · exact iff_of_true (((picked_weight_support V r hr).2 h).trans_le (ENNReal.le_tsum witnessRoute)) h
  · simp [weight_vanishes h, h]

private theorem nullMeasurable_of_collar_support (V : Set ℝ) (f : (Fin 2 → ℝ) → ℝ≥0∞)
    (hs : ∀ r, (∀ i, r i ∈ Ioo (0 : ℝ) 1) → (0 < f r ↔ r 0 ∈ V))
    (hm : AEMeasurable f (Measure.pi fun _ => radialMeasure)) : NullMeasurableSet V radialMeasure := by
  have hpre := hm.nullMeasurableSet_preimage (measurableSet_Ioi (a := (0 : ℝ≥0∞)))
  have hpi : NullMeasurableSet ((fun r : Fin 2 → ℝ => r 0) ⁻¹' V)
      (Measure.pi fun _ => radialMeasure) := by
    apply hpre.congr
    filter_upwards [rough_radial_coordinates_ae 2] with r hr
    exact propext (hs r hr)
  exact (hpi.preimage (measurePreserving_finTwoArrow radialMeasure).symm.quasiMeasurePreserving).of_preimage_fst

/-- Both the selected closed route and the complete positive angular routing sum
fail radial AE measurability for the same real, mean-zero, uniformly bounded profiles. -/
theorem rough_two_vertex_green_nonmeasurable :
    ∃ b : Fin 2 → ℝ → AngularProfile,
      (∀ i r, fourierCoeff (b i r) 0 = 0 ∧ ‖b i r‖ ^ 2 = 2) ∧
      (∃ k : Fin 2 → ℤ, ¬ AEMeasurable (fun r =>
        ENNReal.ofReal (radialCyclicWeight r (fun i => fourierCoeff (b i (r i))) k))
        (Measure.pi fun _ => radialMeasure)) ∧
      ¬ AEMeasurable (fun r => ∑' k : Fin 2 → ℤ,
        ENNReal.ofReal (radialCyclicWeight r (fun i => fourierCoeff (b i (r i))) k))
        (Measure.pi fun _ => radialMeasure) := by
  obtain ⟨V, _, hV⟩ := exists_nonmeasurable_collar_radii
  rw [← radial_measure_eq_open] at hV
  exact ⟨profilePair V, profilePair_bounds V, ⟨witnessRoute, fun h =>
    hV (nullMeasurable_of_collar_support V _ (picked_weight_support V) h)⟩,
    fun h => hV (nullMeasurable_of_collar_support V _ (summed_weight_support V) h)⟩

/-- Integrating one route in its independent durations recovers its Green
weight at almost every tuple of radii. At fixed radii the Fourier coefficients
are constants, so this identity requires no radial measurability assumption. -/
theorem rough_duration_marginal_eq_green_ae {n : ℕ} (S : NormalWordSpectra)
    (b : Fin (n + 2) → ℝ → AngularProfile) (k : Fin (n + 2) → ℤ) :
    ∀ᵐ r ∂Measure.pi (fun _ : Fin (n + 2) => radialMeasure),
      (∫⁻ u, roughRadialHeatIntegrand S b k u r
          ∂Measure.pi (fun _ => collarPositiveMeasure)) =
      ENNReal.ofReal (radialCyclicWeight r (fun i => fourierCoeff (b i (r i))) k) := by
  have hcycles := ae_cyclic_duration_product (n := n) radialMeasure collarPositiveMeasure
    (fun i r s t => ENNReal.ofReal (modeHeatKernel S (k (i+1)) t r s))
    (fun i r s => ENNReal.ofReal ((S.data (k (i+1))).kernel r s))
    (fun i r s => ((modeHeatKernel_measurable S (k (i+1))).comp
      (show Measurable (fun t : ℝ => (t, (r,s))) from measurable_id.prodMk measurable_const)).ennreal_ofReal)
    (fun i => (S.data (k (i+1))).heatKernel_lintegral_green)
  filter_upwards [hcycles, rough_radial_coordinates_ae (n+2)] with r hcycles hr
  unfold roughRadialHeatIntegrand
  have hmeas : Measurable (fun u : Fin (n+2) → ℝ => ∏ i,
      ENNReal.ofReal (modeHeatKernel S (k (i+1)) (u i) (r i) (r (i+1)))) :=
    Finset.measurable_prod _ fun i _ =>
      ((modeHeatKernel_measurable S (k (i+1))).comp
        (show Measurable (fun u : Fin (n+2) → ℝ => (u i, (r i, r (i+1)))) from
          (measurable_pi_apply i).prodMk measurable_const)).ennreal_ofReal
  rw [lintegral_const_mul _ hmeas, hcycles]
  simp_rw [data_kernel_eq_modeRadialGreen S _ (hr _) (hr _)]
  rw [← Finset.prod_mul_distrib, radialCyclicWeight,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg
      (mul_nonneg (rpow_nonneg (hr i).1.le _) (norm_nonneg _))
      (modeRadialGreen_nonneg _ (hr i) (hr (i + 1))))]
  exact Finset.prod_congr rfl fun i _ => (ENNReal.ofReal_mul
    (mul_nonneg (rpow_nonneg (hr i).1.le _) (norm_nonneg _))).symm

/-- An actual two-insertion signed heat route need not have a Lebesgue
integral under the pointwise angular assumptions of the rough-curvature
corollary. Both angular norms are constant throughout the collar. -/
theorem rough_two_vertex_signed_heat_not_integrable :
    ∃ (b : Fin 2 → ℝ → AngularProfile) (k : Fin 2 → ℤ),
      (∀ i r, fourierCoeff (b i r) 0 = 0 ∧ ‖b i r‖ ^ 2 = 2) ∧
      ¬ Integrable (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        roughRadialSignedIntegrand canonicalNormalWordSpectra b k q.1 q.2)
        ((Measure.pi (fun _ : Fin 2 => collarPositiveMeasure)).prod
          (Measure.pi (fun _ : Fin 2 => radialMeasure))) := by
  obtain ⟨b, hb, ⟨k, hk⟩, _⟩ := rough_two_vertex_green_nonmeasurable
  refine ⟨b, k, hb, fun hi => hk ?_⟩
  have hheat : AEMeasurable (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      roughRadialHeatIntegrand canonicalNormalWordSpectra b k q.1 q.2)
      ((Measure.pi (fun _ : Fin 2 => collarPositiveMeasure)).prod
        (Measure.pi (fun _ : Fin 2 => radialMeasure))) := by
    apply hi.aemeasurable.norm.ennreal_ofReal.congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (rough_duration_coordinates_ae 2),
      Measure.quasiMeasurePreserving_snd.ae (rough_radial_coordinates_ae 2)] with q hu hr
    exact rough_radial_signed_integrand_norm _ _ _ _ _ hu hr
  exact hheat.lintegral_prod_left'.congr
    (rough_duration_marginal_eq_green_ae (n := 0) _ b k)

/-- The complete nonnegative sum of the actual heat routes also fails joint
AE measurability. This statement concerns ordinary integration on the joint
duration-radius space before any order of integration is chosen. -/
theorem rough_two_vertex_absolute_heat_nonmeasurable :
    ∃ b : Fin 2 → ℝ → AngularProfile,
      (∀ i r, fourierCoeff (b i r) 0 = 0 ∧ ‖b i r‖ ^ 2 = 2) ∧
      ¬ AEMeasurable (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        ∑' k : Fin 2 → ℤ, roughRadialHeatIntegrand canonicalNormalWordSpectra b k q.1 q.2)
        ((Measure.pi (fun _ : Fin 2 => collarPositiveMeasure)).prod
          (Measure.pi (fun _ : Fin 2 => radialMeasure))) := by
  obtain ⟨b, hb, _, hsum⟩ := rough_two_vertex_green_nonmeasurable
  refine ⟨b, hb, fun hm => hsum (hm.lintegral_prod_left'.congr ?_)⟩
  have hroutes := ae_all_iff.mpr (fun k =>
    rough_duration_marginal_eq_green_ae (n := 0) canonicalNormalWordSpectra b k)
  filter_upwards [hroutes] with r hr
  change (∫⁻ u, ∑' k : Fin 2 → ℤ, roughRadialHeatIntegrand canonicalNormalWordSpectra b k u r
    ∂Measure.pi fun _ => collarPositiveMeasure) = _
  rw [lintegral_tsum]
  · exact tsum_congr hr
  · intro k
    apply Measurable.aemeasurable
    unfold roughRadialHeatIntegrand
    apply Measurable.const_mul
    exact Finset.measurable_prod _ fun i _ =>
      ((modeHeatKernel_measurable canonicalNormalWordSpectra (k (i+1))).comp
        (show Measurable (fun u : Fin 2 → ℝ => (u i, (r i, r (i+1)))) from
          (measurable_pi_apply i).prodMk measurable_const)).ennreal_ofReal

end UV.RoughCurvature

#print axioms UV.RoughCurvature.rough_two_vertex_green_nonmeasurable
#print axioms UV.RoughCurvature.rough_duration_marginal_eq_green_ae
#print axioms UV.RoughCurvature.rough_two_vertex_signed_heat_not_integrable
#print axioms UV.RoughCurvature.rough_two_vertex_absolute_heat_nonmeasurable
