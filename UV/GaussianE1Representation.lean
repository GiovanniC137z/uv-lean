import UV.ComplexExponentialIntegralHalfPlane
import UV.GaussianExactDiscontinuity

/-! Exact principal-E1 representation of the already matched Gaussian
continuation. A pointwise finite-part identity controls the endpoint integral
by its Euclidean zero term, standard logarithm and actual entire remainder. -/

noncomputable section
open MeasureTheory Set Filter Complex Metric
open scoped Topology

namespace UV

def gaussianE1Argument (t m : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  (gaussianWmin t x : ℂ) *
    (((m ^ 2 : ℝ) : ℂ) - (bubbleFeynmanWeight x : ℂ) * z)

theorem complexEin_affine_difference (b A : ℝ) (z : ℂ) :
    complexEin ((b : ℂ) - (A : ℂ) * z) - complexEin (b : ℂ) =
      ∫ v in Ioo (0 : ℝ) 1,
        (Real.exp (-v * b) / v : ℝ) * (1 - Complex.exp (((v * A : ℝ) : ℂ) * z)) := by
  unfold complexEin
  rw [← integral_sub (complexEinIntegrand_integrable _) (complexEinIntegrand_integrable _)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun v => by
    unfold complexEinIntegrand
    dsimp only
    have he : -(v : ℂ) * ((b : ℂ) - (A : ℂ) * z) =
        ((-v * b : ℝ) : ℂ) + (((v * A : ℝ) : ℂ) * z) := by push_cast; ring
    have hb : Complex.exp (-(v : ℂ) * (b : ℂ)) = (Real.exp (-v * b) : ℂ) := by
      simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
    rw [he, Complex.exp_add, hb, ← Complex.ofReal_exp]
    push_cast
    ring)

theorem gaussian_E1_pointwise {t m x : ℝ} (ht : 0 < t) (hm : 0 < m)
    (hx : x ∈ Ioo (0 : ℝ) 1) {z : ℂ} (hz : z ∈ bubbleCutDomain m) :
    complexExponentialIntegral (gaussianE1Argument t m z x) =
      (exponentialIntegral (gaussianWmin t x * m ^ 2) : ℂ) + standardBubbleLog m z x +
        ∫ v in Ioo (0 : ℝ) 1, gaussianRemainderUnitIntegrand t m z (x, v) := by
  have hW : 0 < gaussianWmin t x := div_pos ht (lt_min hx.1 (sub_pos.mpr hx.2))
  have hD := bubble_denominator_slit hm ⟨hx.1.le, hx.2.le⟩ hz
  have harg : gaussianE1Argument t m z x =
      ((gaussianWmin t x * m ^ 2 : ℝ) : ℂ) - (gaussianRemainderScale t x : ℂ) * z := by
    unfold gaussianE1Argument
    rw [← gaussian_Wmin_coefficient hx]
    unfold bubbleFeynmanWeight
    push_cast
    ring
  have hEin := complexEin_affine_difference
    (gaussianWmin t x * m ^ 2) (gaussianRemainderScale t x) z
  have hrem : (∫ v in Ioo (0 : ℝ) 1,
      (Real.exp (-v * (gaussianWmin t x * m ^ 2)) / v : ℝ) *
        (1 - Complex.exp (((v * gaussianRemainderScale t x : ℝ) : ℂ) * z))) =
      ∫ v in Ioo (0 : ℝ) 1, gaussianRemainderUnitIntegrand t m z (x, v) := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun v => by
      unfold gaussianRemainderUnitIntegrand
      dsimp only
      rw [show -v * (gaussianWmin t x * m ^ 2) = -m ^ 2 * (v * gaussianWmin t x) by ring])
  rw [hrem, ← harg] at hEin
  have hreal := complexExponentialIntegral_real (mul_pos hW (sq_pos_of_pos hm))
  unfold complexExponentialIntegral at hreal ⊢
  unfold gaussianE1Argument
  rw [Complex.log_ofReal_mul hW (Complex.slitPlane_ne_zero hD)]
  have hlog : Complex.log ((gaussianWmin t x * m ^ 2 : ℝ) : ℂ) =
      (Real.log (gaussianWmin t x) : ℂ) + Complex.log ((m ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.log_ofReal_mul hW
      (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hm).ne')]
  rw [hlog] at hreal
  unfold standardBubbleLog
  unfold gaussianE1Argument at hEin
  linear_combination hreal + hEin

theorem gaussian_E1_integrable {t m : ℝ} (ht : 0 < t) (hm : 0 < m)
    {z : ℂ} (hz : z ∈ bubbleCutDomain m) :
    IntegrableOn (fun x => complexExponentialIntegral (gaussianE1Argument t m z x))
      (Ioo (0 : ℝ) 1) := by
  have hi₀ : IntegrableOn (fun x => (exponentialIntegral (gaussianWmin t x * m ^ 2) : ℂ))
      (Ioo (0 : ℝ) 1) := by
    simpa only [mul_zero, add_zero] using
      (gaussian_E1_euclidean_integrable ht hm (show (0 : ℝ) ≤ 0 from le_rfl)).ofReal
  have hiL : IntegrableOn (standardBubbleLog m z) (Ioo (0 : ℝ) 1) := by
    have hc : ContinuousOn (standardBubbleLog m z) (Icc (0 : ℝ) 1) := by
      intro x hx
      have h := standardBubbleLog_continuousOn hm (show {z} ⊆ bubbleCutDomain m from
        fun w hw => by simpa only [mem_singleton_iff.mp hw] using hz)
      exact (h (z, x) ⟨mem_singleton z, hx⟩).comp
        (continuous_const.prodMk continuous_id).continuousWithinAt
        (fun y hy => ⟨mem_singleton z, hy⟩)
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hiR : IntegrableOn (fun x =>
      ∫ v in Ioo (0 : ℝ) 1, gaussianRemainderUnitIntegrand t m z (x, v)) (Ioo (0 : ℝ) 1) :=
    (gaussian_remainder_unit_integrable (m := m) ht.le z).integral_prod_left
  apply ((hi₀.add hiL).add hiR).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (gaussian_E1_pointwise ht hm hx hz).symm

/-- Exact source eq:gaussian-E1 on the full specified cut plane. -/
theorem gaussian_bubble_E1 {t m : ℝ} (ht : 0 < t) (hm : 0 < m)
    {z : ℂ} (hz : z ∈ bubbleCutDomain m) :
    gaussianBubbleContinuation t m z =
      (Real.exp (2 * t * m ^ 2) / (16 * Real.pi ^ 2) : ℝ) *
        ∫ x in Ioo (0 : ℝ) 1, complexExponentialIntegral (gaussianE1Argument t m z x) := by
  have hi₀ : IntegrableOn (fun x => (exponentialIntegral (gaussianWmin t x * m ^ 2) : ℂ))
      (Ioo (0 : ℝ) 1) := by
    simpa only [mul_zero, add_zero] using
      (gaussian_E1_euclidean_integrable ht hm (show (0 : ℝ) ≤ 0 from le_rfl)).ofReal
  have hiR := (gaussian_remainder_unit_integrable (m := m) ht.le z).integral_prod_left
  have hL : IntegrableOn (standardBubbleLog m z) (Ioo (0 : ℝ) 1) := by
    apply (((gaussian_E1_integrable ht hm hz).sub hi₀).sub hiR).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp only [Pi.sub_apply]
    rw [gaussian_E1_pointwise ht hm hx hz]
    ring
  have hsplit : (∫ x in Ioo (0 : ℝ) 1,
      complexExponentialIntegral (gaussianE1Argument t m z x)) =
      (∫ x in Ioo (0 : ℝ) 1, (exponentialIntegral (gaussianWmin t x * m ^ 2) : ℂ)) +
        (∫ x in Ioo (0 : ℝ) 1, standardBubbleLog m z x) +
          ∫ x in Ioo (0 : ℝ) 1, ∫ v in Ioo (0 : ℝ) 1,
            gaussianRemainderUnitIntegrand t m z (x, v) := by
    have hadd := integral_add (hi₀.add hL) hiR
    simp only [Pi.add_apply] at hadd
    rw [← integral_add hi₀ hL, ← hadd]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact gaussian_E1_pointwise ht hm hx hz
  have hzero := gaussian_bubble_E1_euclidean ht hm (0 : ScalarMomentum)
  simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at hzero
  rw [hsplit, integral_complex_ofReal]
  unfold gaussianBubbleContinuation gaussianNormalizedBubble standardBubble gaussianRemainder
  rw [integral_Icc_eq_integral_Ioo,
    gaussianUnitMeasure, integral_prod _ (gaussian_remainder_unit_integrable (m := m) ht.le z)]
  rw [hzero]
  push_cast
  ring

end UV
