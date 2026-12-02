import UV.CoordinateWeakHeatIdentity

/-! The first, line-measure form of the coordinate covariance as an actual
weak Fourier average. The line integral is exchanged with the Schwartz-tested
momentum integral using a derived absolute majorant. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped SchwartzMap
namespace UV

theorem coordinateFreeMultiplier_schwartz_integrable (m : ℝ) (ψ : 𝓢(ScalarMomentum, ℂ)) :
    Integrable (fun q : ScalarMomentum => (((‖q‖ ^ 2 + m ^ 2)⁻¹ : ℝ) : ℂ) * ψ q) := by
  have h := coordinateMultiplier_schwartz_integrable (Measure.dirac 0) (by simp) 0 m ψ
  simpa [measureCovarianceMultiplier, laplace] using h

theorem coordinateLineTestJoint_integrable (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (a m : ℝ) (ψ : 𝓢(ScalarMomentum, ℂ)) :
    Integrable (fun p : ScalarMomentum × ℝ =>
      ((exp (-p.2 * (a ^ 2 * ‖p.1‖ ^ 2)) / (‖p.1‖ ^ 2 + m ^ 2) : ℝ) : ℂ) * ψ p.1)
      (volume.prod ρ) := by
  have hbase := (coordinateFreeMultiplier_schwartz_integrable m ψ).norm.mul_prod
    (integrable_const (μ := ρ) (1 : ℝ))
  apply hbase.mono'
  · apply Measurable.aestronglyMeasurable
    exact ((by fun_prop : Measurable (fun p : ScalarMomentum × ℝ =>
      ((exp (-p.2 * (a ^ 2 * ‖p.1‖ ^ 2)) / (‖p.1‖ ^ 2 + m ^ 2) : ℝ) : ℂ))).mul
      (ψ.continuous.measurable.comp measurable_fst))
  · have hτ : ∀ᵐ p : ScalarMomentum × ℝ ∂volume.prod ρ, 0 ≤ p.2 := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_snd)]
      exact Eventually.of_forall (fun _ => lineMeasure_ae_nonnegative ρ hneg)
    filter_upwards [hτ] with p hp
    rcases p with ⟨q, τ⟩
    change 0 ≤ τ at hp
    dsimp only
    have he : exp (-τ * (a ^ 2 * ‖q‖ ^ 2)) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) (by positivity))
    simp only [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ exp (-τ * (a ^ 2 * ‖q‖ ^ 2)) / (‖q‖ ^ 2 + m ^ 2) by positivity),
      Real.norm_of_nonneg (show 0 ≤ (‖q‖ ^ 2 + m ^ 2)⁻¹ by positivity), mul_one]
    have hdiv : exp (-τ * (a ^ 2 * ‖q‖ ^ 2)) / (‖q‖ ^ 2 + m ^ 2) ≤
        (‖q‖ ^ 2 + m ^ 2)⁻¹ := by
      simpa only [one_div] using
        (div_le_div_of_nonneg_right he (show 0 ≤ ‖q‖ ^ 2 + m ^ 2 by positivity))
    exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)

theorem coordinateTemperedCovariance_line_average (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (a m : ℝ) (φ : 𝓢(ScalarMomentum, ℂ)) :
    coordinateTemperedCovariance ρ hneg a m φ =
      ∫ τ : ℝ, (((2 * Real.pi) ^ (-4 : ℤ) : ℝ) *
        ∫ q : ScalarMomentum,
          ((exp (-τ * (a ^ 2 * ‖q‖ ^ 2)) / (‖q‖ ^ 2 + m ^ 2) : ℝ) : ℂ) *
            coordinateFourierSchwartz φ q) ∂ρ := by
  rw [coordinateTemperedCovariance_apply, integral_const_mul]
  congr 1
  calc
    _ = ∫ q : ScalarMomentum, ∫ τ : ℝ,
        ((exp (-τ * (a ^ 2 * ‖q‖ ^ 2)) / (‖q‖ ^ 2 + m ^ 2) : ℝ) : ℂ) *
          coordinateFourierSchwartz φ q ∂ρ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun q => by
        dsimp only
        rw [integral_mul_const, integral_complex_ofReal, integral_div]
        rfl)
    _ = _ := integral_integral_swap
      (coordinateLineTestJoint_integrable ρ hneg a m (coordinateFourierSchwartz φ))

end UV
