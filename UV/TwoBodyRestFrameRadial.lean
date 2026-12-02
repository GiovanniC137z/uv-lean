import UV.TwoBodySpatialPhaseSpace
import UV.RemainingRadialIntegral

/-! The literal three-dimensional radial form of the equal-mass two-body
energy measure in the rest frame. The test function is arbitrary measurable
and nonnegative, and all integrals retain their extended values. In particular
the zero-mass case requires no artificial integrability hypothesis. -/

noncomputable section
open MeasureTheory Set Real
open scoped ENNReal

namespace UV

theorem nonnegative_radial_three (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q : EuclideanSpace ℝ (Fin 3), f ‖q‖) =
      ENNReal.ofReal (4 * π) *
        ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (r ^ 2) * f r := by
  rw [nonnegative_radial_lintegral volume f hf]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub, Nat.cast_ofNat]
  have hb : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      ENNReal.ofReal (π * 4 / 3) := by
    rw [EuclideanSpace.volume_ball_fin_three]
    norm_num
  rw [hb, show (3 : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) from by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 2
  ring

theorem twoBodyTotalEnergy_rest (m : ℝ) (q : TwoBodySpatialMomentum) :
    twoBodyTotalEnergy m 0 q = 2 * sqrt (‖q‖ ^ 2 + m ^ 2) := by
  simp only [twoBodyTotalEnergy, twoBodyOneParticleEnergy, zero_sub, norm_neg]
  ring

theorem twoBodySpatialWeight_rest (m : ℝ) (q : TwoBodySpatialMomentum) :
    twoBodySpatialWeight m 0 q = 1 / (4 * (‖q‖ ^ 2 + m ^ 2)) := by
  simp only [twoBodySpatialWeight, twoBodyOneParticleEnergy, zero_sub, norm_neg]
  rw [mul_assoc, ← pow_two, sq_sqrt (by positivity : 0 ≤ ‖q‖ ^ 2 + m ^ 2)]

/-- The original two-body measure tested against an arbitrary nonnegative
measurable energy function equals the exact rest-frame radial integral.
The single point r=0 is null, so this statement includes m=0. -/
theorem twoBodyEnergyMeasure_rest_radial (m : ℝ) (F : ℝ → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ E, F E ∂twoBodyEnergyMeasure m 0) =
      ENNReal.ofReal (1 / (4 * (2 * π) ^ 2)) *
        ∫⁻ r : ℝ in Ioi 0,
          ENNReal.ofReal (4 * π * r ^ 2 / (r ^ 2 + m ^ 2)) *
            F (2 * sqrt (r ^ 2 + m ^ 2)) := by
  rw [twoBodyEnergyMeasure_lintegral m 0 F hF]
  simp_rw [twoBodyTotalEnergy_rest, twoBodySpatialWeight_rest]
  rw [nonnegative_radial_three
    (fun r => ENNReal.ofReal (1 / (4 * (r ^ 2 + m ^ 2))) *
      F (2 * sqrt (r ^ 2 + m ^ 2))) (by fun_prop)]
  calc
    _ = ∫⁻ r : ℝ in Ioi 0,
        ENNReal.ofReal (((2 * π) ^ 2)⁻¹) *
          (ENNReal.ofReal (4 * π) *
            (ENNReal.ofReal (r ^ 2) *
              (ENNReal.ofReal (1 / (4 * (r ^ 2 + m ^ 2))) *
                F (2 * sqrt (r ^ 2 + m ^ 2))))) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ r : ℝ in Ioi 0,
        ENNReal.ofReal (1 / (4 * (2 * π) ^ 2)) *
          (ENNReal.ofReal (4 * π * r ^ 2 / (r ^ 2 + m ^ 2)) *
            F (2 * sqrt (r ^ 2 + m ^ 2))) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r _hr
      simp only [← mul_assoc]
      congr 1
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ ((2 * π) ^ 2)⁻¹),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((2 * π) ^ 2)⁻¹ * (4 * π)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((2 * π) ^ 2)⁻¹ * (4 * π) * r ^ 2),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (4 * (2 * π) ^ 2))]
      congr 1
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
      ring
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end UV
