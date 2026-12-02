import UV.CoordinateFourierDistribution

/-! The source's initial distributional heat representation at its full
finite-law scope. Neither M₁ nor absence of an atom at zero is assumed.
All parameter pairings are genuine absolutely integrable Bochner integrals. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped SchwartzMap
namespace UV

def coordinateProperFactor (a m : ℝ) (q : ScalarMomentum) (p : ℝ × ℝ) : ℝ :=
  exp (-p.1 * (a ^ 2 * ‖q‖ ^ 2)) * exp (-p.2 * (‖q‖ ^ 2 + m ^ 2))

theorem coordinateProperFactor_nonneg (a m : ℝ) (q : ScalarMomentum) (p : ℝ × ℝ) :
    0 ≤ coordinateProperFactor a m q p := by unfold coordinateProperFactor; positivity

theorem coordinateProperFactor_integrable (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (a m : ℝ) {q : ScalarMomentum} (hq : q ≠ 0) :
    Integrable (coordinateProperFactor a m q) (ρ.prod (volume.restrict (Ioi 0))) := by
  have hD : 0 < ‖q‖ ^ 2 + m ^ 2 := add_pos_of_pos_of_nonneg
    (sq_pos_of_pos (norm_pos_iff.mpr hq)) (sq_nonneg m)
  have hα : IntegrableOn (fun α : ℝ => exp (-α * (‖q‖ ^ 2 + m ^ 2))) (Ioi 0) := by
    have he : (fun α : ℝ => exp (-α * (‖q‖ ^ 2 + m ^ 2))) =
        (fun α => exp (-(‖q‖ ^ 2 + m ^ 2) * α)) := by funext α; congr 1; ring
    rw [he]
    exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hD) 0
  exact (finite_laplace_integrable_nonnegative ρ hneg (by positivity)).mul_prod hα

theorem coordinateProperFactor_integral (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (a m : ℝ) {q : ScalarMomentum} (hq : q ≠ 0) :
    (∫ p, coordinateProperFactor a m q p ∂ρ.prod (volume.restrict (Ioi 0))) =
      measureCovarianceMultiplier ρ a m q := by
  simpa only [coordinateHeatJoint, coordinateProperFactor, norm_mul, stableFourierPhase_norm,
    one_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (exp_nonneg _) (exp_nonneg _))] using
      coordinateHeatJoint_parameter_norm_integral ρ a m 0 hq

theorem coordinateProperFactor_tested_integrable (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (a m : ℝ) (ψ : 𝓢(ScalarMomentum, ℂ)) :
    Integrable (fun z : ScalarMomentum × (ℝ × ℝ) =>
      (coordinateProperFactor a m z.1 z.2 : ℂ) * ψ z.1)
      (volume.prod (ρ.prod (volume.restrict (Ioi 0)))) := by
  have hq : ∀ᵐ q : ScalarMomentum, q ≠ 0 := by simp [ae_iff]
  apply (integrable_prod_iff (by
    unfold coordinateProperFactor
    exact ((by fun_prop : Continuous (fun z : ScalarMomentum × (ℝ × ℝ) =>
      ((exp (-z.2.1 * (a ^ 2 * ‖z.1‖ ^ 2)) *
        exp (-z.2.2 * (‖z.1‖ ^ 2 + m ^ 2)) : ℝ) : ℂ))).mul
      (ψ.continuous.comp continuous_fst)).aestronglyMeasurable)).mpr
  constructor
  · exact hq.mono (fun q hq => (coordinateProperFactor_integrable ρ hneg a m hq).ofReal.mul_const (ψ q))
  · apply (coordinateMultiplier_schwartz_integrable ρ hneg a m ψ).norm.congr
    filter_upwards [hq] with q hq
    simp only [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (coordinateProperFactor_nonneg _ _ _ _), integral_mul_const,
      coordinateProperFactor_integral ρ a m hq,
      Real.norm_of_nonneg (measureCovarianceMultiplier_nonneg _ _ _ _)]

def coordinateHeatTestPair (a m : ℝ) (φ : 𝓢(ScalarMomentum, ℂ)) (p : ℝ × ℝ) : ℂ :=
  ∫ x : ScalarMomentum,
    ((exp (-p.2 * m ^ 2) * stableHeatKernel (p.2 + a ^ 2 * p.1) x : ℝ) : ℂ) * φ x

theorem coordinateHeatTestPair_fourier (a m : ℝ) (φ : 𝓢(ScalarMomentum, ℂ))
    {p : ℝ × ℝ} (hp : 0 < p.2 + a ^ 2 * p.1) :
    coordinateHeatTestPair a m φ p = ((2 * Real.pi) ^ (-4 : ℤ) : ℝ) *
      ∫ q : ScalarMomentum, (coordinateProperFactor a m q p : ℂ) * coordinateFourierSchwartz φ q := by
  have he (q : ScalarMomentum) : coordinateProperFactor a m q p =
      exp (-p.2 * m ^ 2) * exp (-(p.2 + a ^ 2 * p.1) * ‖q‖ ^ 2) := by
    unfold coordinateProperFactor
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  unfold coordinateHeatTestPair
  simp only [Complex.ofReal_mul, mul_assoc]
  rw [integral_const_mul, coordinateHeatKernel_tested_fourier hp, mul_left_comm,
    ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  rw [he, Complex.ofReal_mul, mul_assoc]

theorem coordinateProperBase_width_positive (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (a : ℝ) :
    ∀ᵐ p ∂ρ.prod (volume.restrict (Ioi 0)), 0 < p.2 + a ^ 2 * p.1 := by
  have hs : MeasurableSet {p : ℝ × ℝ | 0 < p.2 + a ^ 2 * p.1} :=
    (isOpen_lt continuous_const (continuous_snd.add (continuous_const.mul continuous_fst))).measurableSet
  rw [Measure.ae_prod_iff_ae_ae hs]
  filter_upwards [lineMeasure_ae_nonnegative ρ hneg] with τ hτ
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
  exact add_pos_of_pos_of_nonneg hα (mul_nonneg (sq_nonneg a) hτ)

theorem coordinateHeatTestPair_integrable (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (a m : ℝ) (φ : 𝓢(ScalarMomentum, ℂ)) :
    Integrable (coordinateHeatTestPair a m φ) (ρ.prod (volume.restrict (Ioi 0))) := by
  have hj := coordinateProperFactor_tested_integrable ρ hneg a m (coordinateFourierSchwartz φ)
  apply (hj.integral_prod_right.const_mul (((2 * Real.pi) ^ (-4 : ℤ) : ℝ) : ℂ)).congr
  filter_upwards [coordinateProperBase_width_positive ρ hneg a] with p hp
  exact (coordinateHeatTestPair_fourier a m φ hp).symm

/-- Equality of the actual tempered covariance and the weak heat-kernel
average, for all Schwartz tests and every finite positive nonnegative law. -/
theorem coordinateTemperedCovariance_heat (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (a m : ℝ) (φ : 𝓢(ScalarMomentum, ℂ)) :
    coordinateTemperedCovariance ρ hneg a m φ =
      ∫ τ : ℝ, (∫ α : ℝ in Ioi 0, ∫ x : ScalarMomentum,
        ((exp (-α * m ^ 2) * stableHeatKernel (α + a ^ 2 * τ) x : ℝ) : ℂ) * φ x) ∂ρ := by
  have hj := coordinateProperFactor_tested_integrable ρ hneg a m (coordinateFourierSchwartz φ)
  have hq : ∀ᵐ q : ScalarMomentum, q ≠ 0 := by simp [ae_iff]
  rw [coordinateTemperedCovariance_apply]
  calc
    _ = ((2 * Real.pi) ^ (-4 : ℤ) : ℝ) *
        ∫ q : ScalarMomentum, ∫ p,
          (coordinateProperFactor a m q p : ℂ) * coordinateFourierSchwartz φ q
          ∂ρ.prod (volume.restrict (Ioi 0)) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hq] with q hq
      rw [integral_mul_const, integral_complex_ofReal, coordinateProperFactor_integral ρ a m hq]
    _ = ∫ p, ((2 * Real.pi) ^ (-4 : ℤ) : ℝ) *
        (∫ q : ScalarMomentum,
          (coordinateProperFactor a m q p : ℂ) * coordinateFourierSchwartz φ q)
          ∂ρ.prod (volume.restrict (Ioi 0)) := by
      rw [integral_integral_swap hj, integral_const_mul]
    _ = ∫ p, coordinateHeatTestPair a m φ p ∂ρ.prod (volume.restrict (Ioi 0)) := by
      apply integral_congr_ae
      filter_upwards [coordinateProperBase_width_positive ρ hneg a] with p hp
      exact (coordinateHeatTestPair_fourier a m φ hp).symm
    _ = _ := integral_prod _ (coordinateHeatTestPair_integrable ρ hneg a m φ)

end UV
