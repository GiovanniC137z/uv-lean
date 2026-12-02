import UV.StablePoisson
import UV.SchwingerEnvelope

/-! General finite-law coordinate covariance: actual Fourier/heat Fubini,
continuity and coincidence normalization from the source inverse first moment.
The argument includes m=0; the single q=0 point is removed only a.e. -/

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology

namespace UV

def measureCovarianceMultiplier (ρ : Measure ℝ) (a m : ℝ) (q : ScalarMomentum) : ℝ :=
  laplace ρ (a ^ 2 * ‖q‖ ^ 2) / (‖q‖ ^ 2 + m ^ 2)

def measureCoordinateCovariance (ρ : Measure ℝ) (a m : ℝ) (x : ScalarMomentum) : ℂ :=
  ((2 * Real.pi) ^ (-4 : ℤ) : ℝ) *
    ∫ q : ScalarMomentum, stableFourierPhase q x * (measureCovarianceMultiplier ρ a m q : ℂ)

def coordinateHeatJoint (a m : ℝ) (x q : ScalarMomentum) (p : ℝ × ℝ) : ℂ :=
  stableFourierPhase q x *
    (Real.exp (-p.1 * (a ^ 2 * ‖q‖ ^ 2)) *
      Real.exp (-p.2 * (‖q‖ ^ 2 + m ^ 2)) : ℝ)

theorem measureCovarianceMultiplier_nonneg (ρ : Measure ℝ) (a m : ℝ) (q : ScalarMomentum) :
    0 ≤ measureCovarianceMultiplier ρ a m q := by
  unfold measureCovarianceMultiplier
  exact div_nonneg (schwinger_full_laplace_nonneg _ _) (by positivity)

theorem measureCovarianceMultiplier_integrable (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0) {a : ℝ} (ha : 0 < a)
    (hM : inverseMoment ρ 1 < ⊤) (m : ℝ) : Integrable (measureCovarianceMultiplier ρ a m) := by
  simpa only [Real.rpow_zero, one_mul, zero_div, add_zero] using
    actual_selected_line_integrable ρ hneg hzero ha (show (0 : ℝ) ≤ 0 from le_rfl) (by simpa using hM) m

theorem measureCoordinateCovariance_integrable (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0) {a : ℝ} (ha : 0 < a)
    (hM : inverseMoment ρ 1 < ⊤) (m : ℝ) (x : ScalarMomentum) :
    Integrable (fun q => stableFourierPhase q x * (measureCovarianceMultiplier ρ a m q : ℂ)) := by
  have hi := measureCovarianceMultiplier_integrable ρ hneg hzero ha (by simpa using hM) m
  apply hi.mono'
  · exact ((stableFourierPhase_continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable).mul
      hi.ofReal.aestronglyMeasurable
  · exact Eventually.of_forall (fun q => by
      rw [norm_mul, stableFourierPhase_norm, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (measureCovarianceMultiplier_nonneg _ _ _ _)])

theorem measureCoordinateCovariance_continuous (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0) {a : ℝ} (ha : 0 < a)
    (hM : inverseMoment ρ 1 < ⊤) (m : ℝ) : Continuous (measureCoordinateCovariance ρ a m) := by
  unfold measureCoordinateCovariance
  apply continuous_const.mul
  apply continuous_of_dominated
    (fun x => (measureCoordinateCovariance_integrable ρ hneg hzero ha hM m x).aestronglyMeasurable)
  · intro x
    exact Eventually.of_forall (fun q => by
      rw [norm_mul, stableFourierPhase_norm, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (measureCovarianceMultiplier_nonneg _ _ _ _)])
  · exact measureCovarianceMultiplier_integrable ρ hneg hzero ha (by simpa using hM) m
  · exact Eventually.of_forall (fun q =>
      (stableFourierPhase_continuous.comp (continuous_const.prodMk continuous_id)).mul continuous_const)

theorem coordinateHeatJoint_parameter_integrable (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0)
    (a m : ℝ) (x : ScalarMomentum) {q : ScalarMomentum} (hq : q ≠ 0) :
    Integrable (coordinateHeatJoint a m x q) (ρ.prod (volume.restrict (Ioi 0))) := by
  have hτ : Integrable (fun τ : ℝ => Real.exp (-τ * (a ^ 2 * ‖q‖ ^ 2))) ρ := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    filter_upwards [ae_positive_of_support_no_atom ρ hneg hzero] with τ hτ
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ.le) (by positivity))
  have hD : 0 < ‖q‖ ^ 2 + m ^ 2 := add_pos_of_pos_of_nonneg
    (sq_pos_of_pos (norm_pos_iff.mpr hq)) (sq_nonneg m)
  have hα : IntegrableOn (fun α : ℝ => Real.exp (-α * (‖q‖ ^ 2 + m ^ 2))) (Ioi 0) := by
    have he : (fun α : ℝ => Real.exp (-α * (‖q‖ ^ 2 + m ^ 2))) =
        (fun α => Real.exp (-(‖q‖ ^ 2 + m ^ 2) * α)) := by funext α; congr 1; ring
    rw [he]
    exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hD) 0
  exact (hτ.mul_prod hα).ofReal.const_mul (stableFourierPhase q x)

theorem coordinateHeatJoint_parameter_norm_integral (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (a m : ℝ) (x : ScalarMomentum) {q : ScalarMomentum} (hq : q ≠ 0) :
    (∫ p, ‖coordinateHeatJoint a m x q p‖ ∂ρ.prod (volume.restrict (Ioi 0))) =
      measureCovarianceMultiplier ρ a m q := by
  have hD : 0 < ‖q‖ ^ 2 + m ^ 2 := add_pos_of_pos_of_nonneg
    (sq_pos_of_pos (norm_pos_iff.mpr hq)) (sq_nonneg m)
  have hα : (∫ α : ℝ in Ioi 0, Real.exp (-α * (‖q‖ ^ 2 + m ^ 2))) =
      (‖q‖ ^ 2 + m ^ 2)⁻¹ := by
    have he : (fun α : ℝ => Real.exp (-α * (‖q‖ ^ 2 + m ^ 2))) =
        (fun α => Real.exp (-(‖q‖ ^ 2 + m ^ 2) * α)) := by funext α; congr 1; ring
    rw [he, integral_exp_mul_Ioi (neg_lt_zero.mpr hD) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp [hD.ne']
  simp only [coordinateHeatJoint, norm_mul, stableFourierPhase_norm, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
  rw [integral_prod_mul (fun τ : ℝ => Real.exp (-τ * (a ^ 2 * ‖q‖ ^ 2)))
    (fun α : ℝ => Real.exp (-α * (‖q‖ ^ 2 + m ^ 2))), hα]
  rfl

theorem coordinateHeatJoint_parameter_integral (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (a m : ℝ) (x : ScalarMomentum) {q : ScalarMomentum} (hq : q ≠ 0) :
    (∫ p, coordinateHeatJoint a m x q p ∂ρ.prod (volume.restrict (Ioi 0))) =
      stableFourierPhase q x * (measureCovarianceMultiplier ρ a m q : ℂ) := by
  have he : (fun p => coordinateHeatJoint a m x q p) =
      (fun p => stableFourierPhase q x * (‖coordinateHeatJoint a m x q p‖ : ℂ)) := by
    funext p
    simp only [coordinateHeatJoint, norm_mul, stableFourierPhase_norm, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
  rw [he, integral_const_mul, integral_complex_ofReal,
    coordinateHeatJoint_parameter_norm_integral ρ a m x hq]

theorem coordinateHeatJoint_integrable (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0) {a : ℝ} (ha : 0 < a)
    (hM : inverseMoment ρ 1 < ⊤) (m : ℝ) (x : ScalarMomentum) :
    Integrable (fun p : ScalarMomentum × (ℝ × ℝ) => coordinateHeatJoint a m x p.1 p.2)
      (volume.prod (ρ.prod (volume.restrict (Ioi 0)))) := by
  have hq : ∀ᵐ q : ScalarMomentum, q ≠ 0 := by rw [ae_iff]; simp
  have hmeas : Measurable (fun p : ScalarMomentum × (ℝ × ℝ) => coordinateHeatJoint a m x p.1 p.2) := by
    unfold coordinateHeatJoint stableFourierPhase
    fun_prop
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
  constructor
  · exact hq.mono (fun _ hq' => coordinateHeatJoint_parameter_integrable ρ hneg hzero a m x hq')
  · apply (measureCovarianceMultiplier_integrable ρ hneg hzero ha hM m).congr
    filter_upwards [hq] with q hq'
    exact (coordinateHeatJoint_parameter_norm_integral ρ a m x hq').symm

theorem coordinateHeatJoint_gaussian (a m τ α : ℝ) (x : ScalarMomentum)
    (hw : 0 < α + a ^ 2 * τ) :
    ((2 * Real.pi) ^ (-4 : ℤ) : ℝ) *
      (∫ q : ScalarMomentum, coordinateHeatJoint a m x q (τ, α)) =
        (Real.exp (-α * m ^ 2) * stableHeatKernel (α + a ^ 2 * τ) x : ℝ) := by
  have he : (fun q : ScalarMomentum => coordinateHeatJoint a m x q (τ, α)) =
      (fun q => (Real.exp (-α * m ^ 2) : ℂ) * stableGaussianWave (α + a ^ 2 * τ) x q) := by
    funext q
    unfold coordinateHeatJoint stableGaussianWave
    rw [stableFourierPhase_comm q x]
    dsimp only
    have hexp : Real.exp (-τ * (a ^ 2 * ‖q‖ ^ 2)) * Real.exp (-α * (‖q‖ ^ 2 + m ^ 2)) =
        Real.exp (-α * m ^ 2) * Real.exp (-(α + a ^ 2 * τ) * ‖q‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    push_cast
    ring
  rw [he, integral_const_mul, ← mul_assoc, mul_comm _ (Real.exp (-α * m ^ 2) : ℂ),
    mul_assoc, stableHeatKernel_inverseFourier hw]
  exact (Complex.ofReal_mul _ _).symm

/-- Exact source eq:coordinate-heat-form, with source M1 and no atom at zero.
Both massive and massless covariances are ordinary continuous functions. -/
theorem measureCoordinateCovariance_heat (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0) {a : ℝ} (ha : 0 < a)
    (hM : inverseMoment ρ 1 < ⊤) (m : ℝ) (x : ScalarMomentum) :
    measureCoordinateCovariance ρ a m x =
      ((∫ τ : ℝ, (∫ α : ℝ in Ioi 0,
        Real.exp (-α * m ^ 2) * stableHeatKernel (α + a ^ 2 * τ) x) ∂ρ : ℝ) : ℂ) := by
  have hj := coordinateHeatJoint_integrable ρ hneg hzero ha hM m x
  have hq : ∀ᵐ q : ScalarMomentum, q ≠ 0 := by rw [ae_iff]; simp
  unfold measureCoordinateCovariance
  calc
    _ = ((2 * Real.pi) ^ (-4 : ℤ) : ℝ) *
        ∫ q : ScalarMomentum, ∫ p, coordinateHeatJoint a m x q p
          ∂ρ.prod (volume.restrict (Ioi 0)) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hq] with q hq'
      exact (coordinateHeatJoint_parameter_integral ρ a m x hq').symm
    _ = ((2 * Real.pi) ^ (-4 : ℤ) : ℝ) *
        ∫ p, (∫ q : ScalarMomentum, coordinateHeatJoint a m x q p)
          ∂ρ.prod (volume.restrict (Ioi 0)) := by
      rw [integral_integral_swap hj]
    _ = ∫ τ : ℝ, (∫ α : ℝ in Ioi 0,
        ((2 * Real.pi) ^ (-4 : ℤ) : ℝ) *
          (∫ q : ScalarMomentum, coordinateHeatJoint a m x q (τ, α))) ∂ρ := by
      rw [← integral_const_mul, integral_prod _ (hj.integral_prod_right.const_mul _)]
    _ = ∫ τ : ℝ, (∫ α : ℝ in Ioi 0,
        ((Real.exp (-α * m ^ 2) * stableHeatKernel (α + a ^ 2 * τ) x : ℝ) : ℂ)) ∂ρ := by
      apply integral_congr_ae
      filter_upwards [ae_positive_of_support_no_atom ρ hneg hzero] with τ hτ
      apply setIntegral_congr_fun measurableSet_Ioi
      intro α hα
      have hαpos : 0 < α := hα
      exact coordinateHeatJoint_gaussian a m τ α x (by positivity)
    _ = _ := by simp_rw [integral_complex_ofReal]

theorem measureCoordinateCovariance_zero (ρ : Measure ℝ) (a m : ℝ) :
    measureCoordinateCovariance ρ a m 0 =
      (((2 * Real.pi) ^ (-4 : ℤ) * ∫ q : ScalarMomentum,
        measureCovarianceMultiplier ρ a m q : ℝ) : ℂ) := by
  unfold measureCoordinateCovariance
  simp only [stableFourierPhase, inner_zero_right, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, integral_complex_ofReal, Complex.ofReal_mul]

theorem measureCoordinateCovariance_coincidence_bound (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0) {a : ℝ} (ha : 0 < a)
    (hM : inverseMoment ρ 1 < ⊤) (m : ℝ) :
    (measureCoordinateCovariance ρ a m 0).re ≤
      (inverseMoment ρ 1).toReal / (16 * Real.pi ^ 2 * a ^ 2) := by
  have hb := actual_selected_line_integral_le ρ hneg hzero ha
    (show (0 : ℝ) ≤ 0 from le_rfl) (by simpa using hM) m
  simp only [Real.rpow_zero, one_mul, zero_div, add_zero, sub_zero, Real.Gamma_one, mul_one] at hb
  rw [measureCoordinateCovariance_zero, Complex.ofReal_re]
  calc
    _ ≤ (2 * Real.pi) ^ (-4 : ℤ) *
        (Real.pi ^ 2 * a ^ (-2 : ℝ) * (inverseMoment ρ 1).toReal) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
      rw [stableFourier_prefactor, Real.rpow_neg ha.le, Real.rpow_ofNat]
      field_simp

theorem measureCoordinateCovariance_massless_coincidence (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0) {a : ℝ} (ha : 0 < a)
    (hM : inverseMoment ρ 1 < ⊤) :
    measureCoordinateCovariance ρ a 0 0 =
      ((inverseMoment ρ 1).toReal / (16 * Real.pi ^ 2 * a ^ 2) : ℝ) := by
  have h := massless_selectedLine_integral ρ ha (show (0 : ℝ) ≤ 0 from le_rfl) (by simpa using hM)
  simp only [Real.rpow_zero, one_mul, zero_div, add_zero, sub_zero, Real.Gamma_one, mul_one] at h
  have he (q : ScalarMomentum) : selectedLine ρ a 0 q = measureCovarianceMultiplier ρ a 0 q := by
    unfold selectedLine measureCovarianceMultiplier
    rw [positiveLaplace_toReal_eq_laplace ρ hneg hzero (by positivity)]
  simp_rw [he] at h
  rw [measureCoordinateCovariance_zero, h]
  congr 1
  rw [stableFourier_prefactor, Real.rpow_neg ha.le, Real.rpow_ofNat]
  field_simp

theorem stable_half_massless_coincidence {a : ℝ} (ha : 0 < a) :
    measureCoordinateCovariance (oqedMeasure 0) a 0 0 =
      (1 / (8 * Real.pi ^ 2 * a ^ 2) : ℝ) := by
  have hneg : oqedMeasure 0 (Iio 0) = 0 :=
    measure_mono_null Iio_subset_Iic_self (oqedMeasure_nonnegative_support 0)
  rw [measureCoordinateCovariance_massless_coincidence (oqedMeasure 0) hneg
    (oqedMeasure_no_atom 0 0) ha (by rw [oqedInverseMoment_zero_one]; norm_num),
    oqedInverseMoment_zero_one]
  norm_num
  field_simp
  ring

end UV
