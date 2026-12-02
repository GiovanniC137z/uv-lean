import UV.CoordinateTemperedMultiplier
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The precise regularity replacing the ambiguous boundedness wording in
the coordinate-space paragraph: the full covariance multiplier is locally
integrable even in the massless case and without inverse moments. -/

noncomputable section
open MeasureTheory Set Real Filter Metric
open scoped SchwartzMap
namespace UV

theorem coordinateHeatKernel_test_integrable {t : ℝ} (ht : 0 < t)
    (φ : 𝓢(ScalarMomentum, ℂ)) :
    Integrable (fun x : ScalarMomentum => (stableHeatKernel t x : ℂ) * φ x) := by
  apply ((stableHeatKernel_integrable ht).const_mul (SchwartzMap.seminorm ℝ 0 0 φ)).mono'
    ((Complex.continuous_ofReal.comp (stableHeatKernel_continuous t)).mul φ.continuous).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [norm_mul, Function.comp_apply, Complex.norm_real, Real.norm_of_nonneg (stableHeatKernel_nonneg t x)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left
    (SchwartzMap.norm_le_seminorm ℝ φ x) (stableHeatKernel_nonneg t x)

theorem coordinateHeat_proper_test_integrable (a m α τ : ℝ)
    (hw : 0 < α + a ^ 2 * τ) (φ : 𝓢(ScalarMomentum, ℂ)) :
    Integrable (fun x : ScalarMomentum =>
      ((exp (-α * m ^ 2) * stableHeatKernel (α + a ^ 2 * τ) x : ℝ) : ℂ) * φ x) := by
  simpa only [Complex.ofReal_mul, mul_assoc] using
    (coordinateHeatKernel_test_integrable hw φ).const_mul (exp (-α * m ^ 2) : ℂ)

theorem coordinateCoulomb_integrableOn_closedBall (R : ℝ) :
    IntegrableOn (fun q : ScalarMomentum => (‖q‖ ^ 2)⁻¹) (closedBall 0 R) := by
  have hg : Integrable (fun q : ScalarMomentum => (‖q‖ ^ 2)⁻¹ * exp (-‖q‖ ^ 2)) := by
    have h := massless_gaussian_integrable (d := 0) (b := 1) (by norm_num) (by norm_num)
    simpa only [zero_sub, Real.rpow_neg (norm_nonneg _), Real.rpow_two, neg_one_mul] using h
  apply (hg.const_mul (exp (R ^ 2))).integrableOn.mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with q hq
  have hqR : ‖q‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hq
  have hR : 0 ≤ R := (norm_nonneg q).trans hqR
  have hs : ‖q‖ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ (norm_nonneg q) hR).mpr hqR
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ = exp (‖q‖ ^ 2) * ((‖q‖ ^ 2)⁻¹ * exp (-‖q‖ ^ 2)) := by rw [exp_neg]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hs) (by positivity)

theorem measureCovarianceMultiplier_integrableOn_closedBall (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (a m R : ℝ) :
    IntegrableOn (measureCovarianceMultiplier ρ a m) (closedBall 0 R) := by
  apply ((coordinateCoulomb_integrableOn_closedBall R).const_mul (ρ.real univ)).mono'
    (measureCovarianceMultiplier_measurable ρ a m).aestronglyMeasurable
  have hq : ∀ᵐ q : ScalarMomentum ∂volume.restrict (closedBall 0 R), q ≠ 0 :=
    ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [hq] with q hq
  rw [Real.norm_of_nonneg (measureCovarianceMultiplier_nonneg _ _ _ _)]
  exact measureCovarianceMultiplier_coulomb_bound ρ hneg a m hq

theorem measureCovarianceMultiplier_locallyIntegrable (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (a m : ℝ) :
    LocallyIntegrable (measureCovarianceMultiplier ρ a m) := by
  intro q
  refine ⟨closedBall 0 (‖q‖ + 1), closedBall_mem_nhds_of_mem ?_,
    measureCovarianceMultiplier_integrableOn_closedBall ρ hneg a m (‖q‖ + 1)⟩
  simp only [mem_ball, dist_zero_right]
  linarith

end UV
