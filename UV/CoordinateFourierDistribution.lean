import UV.CoordinateTemperedMultiplier

/-! The physical inverse-Fourier convention as an actual continuous linear
functional on Schwartz space, and tested Gaussian Fourier duality. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped SchwartzMap FourierTransform RealInnerProductSpace
namespace UV

def coordinateFourierDilation : ScalarMomentum ≃L[ℝ] ScalarMomentum :=
  (LinearEquiv.smulOfNeZero ℝ ScalarMomentum (-(2 * Real.pi)⁻¹)
    (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)))).toContinuousLinearEquiv

def coordinateFourierSchwartz : 𝓢(ScalarMomentum, ℂ) →L[ℂ] 𝓢(ScalarMomentum, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ coordinateFourierDilation).comp
    (SchwartzMap.fourierTransformCLM ℂ)

theorem coordinateFourierSchwartz_apply (φ : 𝓢(ScalarMomentum, ℂ)) (q : ScalarMomentum) :
    coordinateFourierSchwartz φ q = ∫ x, stableFourierPhase q x * φ x := by
  change Real.fourierIntegral φ (-(2 * Real.pi)⁻¹ • q) = _
  rw [Real.fourierIntegral_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul]
  congr 1
  unfold stableFourierPhase
  congr 1
  simp only [inner_smul_right]
  rw [real_inner_comm q x]
  push_cast
  field_simp [Real.pi_ne_zero]

def coordinateTemperedCovariance (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (a m : ℝ) : 𝓢(ScalarMomentum, ℂ) →L[ℂ] ℂ :=
  letI := coordinateMultiplierMeasure_temperate ρ hneg a m
  (((2 * Real.pi) ^ (-4 : ℤ) : ℝ) : ℂ) •
    (SchwartzMap.integralCLM ℂ (coordinateMultiplierMeasure ρ a m)).comp coordinateFourierSchwartz

theorem coordinateTemperedCovariance_apply (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (a m : ℝ) (φ : 𝓢(ScalarMomentum, ℂ)) :
    coordinateTemperedCovariance ρ hneg a m φ =
      ((2 * Real.pi) ^ (-4 : ℤ) : ℝ) *
        ∫ q, (measureCovarianceMultiplier ρ a m q : ℂ) * coordinateFourierSchwartz φ q := by
  change _ * (∫ q, coordinateFourierSchwartz φ q ∂coordinateMultiplierMeasure ρ a m) = _
  rw [coordinateMultiplierMeasure, integral_withDensity_eq_integral_toReal_smul
    (measureCovarianceMultiplier_measurable ρ a m).ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (measureCovarianceMultiplier_nonneg _ _ _ _), Complex.real_smul]

theorem coordinateHeatKernel_tested_fourier {t : ℝ} (ht : 0 < t)
    (φ : 𝓢(ScalarMomentum, ℂ)) :
    (∫ x : ScalarMomentum, (stableHeatKernel t x : ℂ) * φ x) =
      ((2 * Real.pi) ^ (-4 : ℤ) : ℝ) *
        ∫ q : ScalarMomentum, (exp (-t * ‖q‖ ^ 2) : ℂ) * coordinateFourierSchwartz φ q := by
  have hj : Integrable (fun p : ScalarMomentum × ScalarMomentum =>
      φ p.1 * stableGaussianWave t p.1 p.2) (volume.prod volume) := by
    apply (φ.integrable.norm.mul_prod (scalar_gaussian_integrable ht)).mono'
    · unfold stableGaussianWave stableFourierPhase
      exact (φ.continuous.comp continuous_fst |>.mul (by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall (fun p => by rw [norm_mul, stableGaussianWave_norm])
  calc
    _ = ((2 * Real.pi) ^ (-4 : ℤ) : ℝ) *
        ∫ x : ScalarMomentum, ∫ q : ScalarMomentum, φ x * stableGaussianWave t x q := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [integral_const_mul, mul_left_comm,
        stableHeatKernel_inverseFourier ht]
      ring
    _ = ((2 * Real.pi) ^ (-4 : ℤ) : ℝ) *
        ∫ q : ScalarMomentum, ∫ x : ScalarMomentum, φ x * stableGaussianWave t x q := by
      rw [integral_integral_swap hj]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with q
      rw [coordinateFourierSchwartz_apply, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [stableGaussianWave, stableFourierPhase_comm x q]
      ring

end UV
