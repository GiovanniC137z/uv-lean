import UV.CoordinateFourierDistribution

/-! Identification of the initial tempered covariance with its ordinary
continuous representative under exactly the source coincidence hypotheses. -/

noncomputable section
open MeasureTheory Set Filter
open scoped SchwartzMap
namespace UV

theorem coordinateOrdinaryFourierJoint_integrable (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0) {a : ℝ} (ha : 0 < a)
    (hM : inverseMoment ρ 1 < ⊤) (m : ℝ) (φ : 𝓢(ScalarMomentum, ℂ)) :
    Integrable (fun p : ScalarMomentum × ScalarMomentum =>
      (measureCovarianceMultiplier ρ a m p.1 : ℂ) * (stableFourierPhase p.1 p.2 * φ p.2))
      (volume.prod volume) := by
  have hi := measureCovarianceMultiplier_integrable ρ hneg hzero ha hM m
  apply (hi.norm.mul_prod φ.integrable.norm).mono'
  · have hleft : AEStronglyMeasurable
        (fun p : ScalarMomentum × ScalarMomentum => (measureCovarianceMultiplier ρ a m p.1 : ℂ))
        (volume.prod volume) := hi.ofReal.aestronglyMeasurable.comp_fst
    have hright : AEStronglyMeasurable (fun p : ScalarMomentum × ScalarMomentum => φ p.2)
        (volume.prod volume) := φ.integrable.aestronglyMeasurable.comp_snd
    exact hleft.mul (stableFourierPhase_continuous.aestronglyMeasurable.mul hright)
  · exact Eventually.of_forall (fun p => by
      rw [norm_mul, norm_mul, stableFourierPhase_norm, one_mul, Complex.norm_real])

theorem coordinateOrdinary_inner_test (ρ : Measure ℝ) (a m : ℝ)
    (φ : 𝓢(ScalarMomentum, ℂ)) (x : ScalarMomentum) :
    ((2 * Real.pi) ^ (-4 : ℤ) : ℝ) *
        (∫ q : ScalarMomentum, (measureCovarianceMultiplier ρ a m q : ℂ) *
          (stableFourierPhase q x * φ x)) = measureCoordinateCovariance ρ a m x * φ x := by
  rw [measureCoordinateCovariance, mul_assoc, ← integral_mul_const]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun _ => by ring)

theorem measureCoordinateCovariance_test_integrable (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0) {a : ℝ} (ha : 0 < a)
    (hM : inverseMoment ρ 1 < ⊤) (m : ℝ) (φ : 𝓢(ScalarMomentum, ℂ)) :
    Integrable (fun x => measureCoordinateCovariance ρ a m x * φ x) := by
  have hj := coordinateOrdinaryFourierJoint_integrable ρ hneg hzero ha hM m φ
  apply (hj.integral_prod_right.const_mul (((2 * Real.pi) ^ (-4 : ℤ) : ℝ) : ℂ)).congr
  exact Eventually.of_forall (coordinateOrdinary_inner_test ρ a m φ)

theorem coordinateTemperedCovariance_eq_ordinary (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0) {a : ℝ} (ha : 0 < a)
    (hM : inverseMoment ρ 1 < ⊤) (m : ℝ) (φ : 𝓢(ScalarMomentum, ℂ)) :
    coordinateTemperedCovariance ρ hneg a m φ =
      ∫ x, measureCoordinateCovariance ρ a m x * φ x := by
  have hj := coordinateOrdinaryFourierJoint_integrable ρ hneg hzero ha hM m φ
  rw [coordinateTemperedCovariance_apply]
  calc
    _ = ((2 * Real.pi) ^ (-4 : ℤ) : ℝ) *
        ∫ q : ScalarMomentum, ∫ x : ScalarMomentum,
          (measureCovarianceMultiplier ρ a m q : ℂ) * (stableFourierPhase q x * φ x) := by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall (fun q => by
        dsimp only
        rw [coordinateFourierSchwartz_apply, integral_const_mul])
    _ = ((2 * Real.pi) ^ (-4 : ℤ) : ℝ) *
        ∫ x : ScalarMomentum, ∫ q : ScalarMomentum,
          (measureCovarianceMultiplier ρ a m q : ℂ) * (stableFourierPhase q x * φ x) := by
      rw [integral_integral_swap hj]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (coordinateOrdinary_inner_test ρ a m φ)

end UV
