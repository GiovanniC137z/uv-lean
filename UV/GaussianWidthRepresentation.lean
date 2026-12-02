import UV.GaussianDecomposition
import UV.ExponentialIntegral

/-! The unsubtracted Gaussian W representation, with its actual positive
proper-time Jacobian and Fubini exchange. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace UV

def gaussianWidthKernel (m w : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-m ^ 2 * (p.1 + p.2)) / (p.1 + p.2) ^ 2 *
    Real.exp (-(p.1 * p.2 / (p.1 + p.2)) * w)

theorem gaussianWidthKernel_measurable (m w : ℝ) : Measurable (gaussianWidthKernel m w) := by
  unfold gaussianWidthKernel
  fun_prop

theorem gaussianWidthKernel_nonneg (m w : ℝ) (p : ℝ × ℝ) :
    0 ≤ gaussianWidthKernel m w p := by unfold gaussianWidthKernel; positivity

theorem gaussian_proper_width_identity (t m w : ℝ) (p : ℝ × ℝ) :
    gaussianProperCoefficient t m w p =
      (Real.exp (2 * t * m ^ 2) / (16 * Real.pi ^ 2)) *
        gaussianWidthKernel m w (t + p.1, t + p.2) := by
  have he : Real.exp (2 * t * m ^ 2) *
      Real.exp (-m ^ 2 * ((t + p.1) + (t + p.2))) =
        Real.exp (-m ^ 2 * (p.1 + p.2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold gaussianProperCoefficient gaussianWidthKernel
  dsimp only
  rw [show Real.exp (2 * t * m ^ 2) / (16 * Real.pi ^ 2) *
      (Real.exp (-m ^ 2 * ((t + p.1) + (t + p.2))) / ((t + p.1) + (t + p.2)) ^ 2 *
        Real.exp (-((t + p.1) * (t + p.2) / ((t + p.1) + (t + p.2))) * w)) =
      (Real.exp (2 * t * m ^ 2) * Real.exp (-m ^ 2 * ((t + p.1) + (t + p.2)))) /
        (16 * Real.pi ^ 2 * ((t + p.1) + (t + p.2)) ^ 2) *
          Real.exp (-((t + p.1) * (t + p.2) / ((t + p.1) + (t + p.2))) * w) by
      simp only [div_eq_mul_inv, mul_inv_rev]; ring]
  rw [he]

theorem gaussian_bubble_width_representation {t m : ℝ} (ht : 0 < t) (hm : 0 < m)
    (P : ScalarMomentum) : gaussianBubbleEuclidean t m P =
      Real.exp (2 * t * m ^ 2) / (16 * Real.pi ^ 2) *
        ∫ p, gaussianWidthKernel m (‖P‖ ^ 2) p
          ∂(volume.restrict (Ioi t)).prod (volume.restrict (Ioi t)) := by
  rw [gaussian_bubble_proper_representation ht hm P]
  simp_rw [gaussian_proper_width_identity]
  rw [integral_const_mul, gaussian_two_time_shift _ _ (gaussianWidthKernel_measurable _ _)]

theorem gaussian_width_kernel_cutoff {t : ℝ} (ht : 0 < t) (m w : ℝ) :
    (∫ p, gaussianWidthKernel m w p ∂(volume.restrict (Ioi t)).prod (volume.restrict (Ioi t))) =
      ∫ p, p.1 * (if t < p.1 * p.2 ∧ t < p.1 * (1 - p.2) then
          gaussianWidthKernel m w (p.1 * p.2, p.1 * (1 - p.2)) else 0)
        ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let Q : Set (ℝ × ℝ) := (Ioi t) ×ˢ (Ioi t)
  have hQ : MeasurableSet Q := measurableSet_Ioi.prod measurableSet_Ioi
  have hf : Measurable (Q.indicator (gaussianWidthKernel m w)) :=
    (gaussianWidthKernel_measurable m w).indicator hQ
  have hsub : Q ⊆ (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)) := by
    intro p hp
    exact ⟨ht.trans hp.1, ht.trans hp.2⟩
  have hleft : (∫ p, Q.indicator (gaussianWidthKernel m w) p
      ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) =
      ∫ p, gaussianWidthKernel m w p ∂(volume.restrict (Ioi t)).prod (volume.restrict (Ioi t)) := by
    simp only [Measure.prod_restrict]
    rw [integral_indicator hQ, Measure.restrict_restrict hQ, inter_eq_left.mpr hsub]
  rw [← hleft, positive_feynman_time_real _ hf]
  · apply integral_congr_ae
    filter_upwards with p
    simp only [Q, indicator, mem_prod, mem_Ioi]
  · intro a _ b _
    exact indicator_nonneg (fun p _ => gaussianWidthKernel_nonneg m w p) _

theorem gaussian_feynman_width_kernel {m w S x : ℝ} (hS : 0 < S) :
    S * gaussianWidthKernel m w (S * x, S * (1 - x)) =
      Real.exp (-S * (m ^ 2 + x * (1 - x) * w)) / S := by
  have hsum : S * x + S * (1 - x) = S := by ring
  have hlam : (S * x) * (S * (1 - x)) / S = S * (x * (1 - x)) := by
    field_simp [hS.ne']
  unfold gaussianWidthKernel
  dsimp only
  rw [hsum, hlam]
  have he : Real.exp (-m ^ 2 * S) * Real.exp (-(S * (x * (1 - x))) * w) =
      Real.exp (-S * (m ^ 2 + x * (1 - x) * w)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [show S * (Real.exp (-m ^ 2 * S) / S ^ 2 *
      Real.exp (-(S * (x * (1 - x))) * w)) =
        (Real.exp (-m ^ 2 * S) * Real.exp (-(S * (x * (1 - x))) * w)) / S by
    field_simp [hS.ne']]
  rw [he]

def gaussianWidthTailIntegrand (t m w : ℝ) (p : ℝ × ℝ) : ℝ :=
  if gaussianWmin t p.2 < p.1 then
    Real.exp (-p.1 * (m ^ 2 + p.2 * (1 - p.2) * w)) / p.1 else 0

theorem gaussian_width_tail_measurable (t m w : ℝ) : Measurable (gaussianWidthTailIntegrand t m w) := by
  unfold gaussianWidthTailIntegrand
  apply Measurable.ite
  · exact measurableSet_lt (by unfold gaussianWmin; fun_prop) measurable_fst
  · fun_prop
  · exact measurable_const

theorem gaussian_width_tail_integrable {t m w : ℝ}
    (ht : 0 < t) (hm : 0 < m) (hw : 0 ≤ w) :
    Integrable (gaussianWidthTailIntegrand t m w)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  have hi : IntegrableOn (fun S : ℝ => Real.exp (-m ^ 2 * S)) (Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hm)) 0
  apply ((hi.comp_fst (volume.restrict (Ioo (0 : ℝ) 1))).div_const t).mono'
    (gaussian_width_tail_measurable t m w).aestronglyMeasurable
  filter_upwards [gaussian_feynman_parameters] with p hp
  have hS : 0 < p.1 := hp.1
  have hx := hp.2
  unfold gaussianWidthTailIntegrand
  split_ifs with hcut
  · have hmin : 0 < min p.2 (1 - p.2) := lt_min hx.1 (sub_pos.mpr hx.2)
    have hmin1 : min p.2 (1 - p.2) ≤ 1 := (min_le_left _ _).trans hx.2.le
    have htW : t ≤ gaussianWmin t p.2 := by
      unfold gaussianWmin
      exact (le_div_iff₀ hmin).mpr (mul_le_of_le_one_right ht.le hmin1)
    have htS : t < p.1 := htW.trans_lt hcut
    have hc : 0 ≤ p.2 * (1 - p.2) * w :=
      mul_nonneg (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)) hw
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ Real.exp (-m ^ 2 * p.1) / p.1 := by
        apply div_le_div_of_nonneg_right _ hS.le
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hS.le hc]
      _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_nonneg _) ht htS.le
  · simp only [norm_zero]
    exact div_nonneg (Real.exp_nonneg _) ht.le

theorem gaussian_width_kernel_tail {t m w : ℝ} (ht : 0 < t) (hm : 0 < m) (hw : 0 ≤ w) :
    (∫ p, gaussianWidthKernel m w p ∂(volume.restrict (Ioi t)).prod (volume.restrict (Ioi t))) =
      ∫ x in Ioo (0 : ℝ) 1, ∫ W in Ioi (gaussianWmin t x),
        Real.exp (-W * (m ^ 2 + x * (1 - x) * w)) / W := by
  rw [gaussian_width_kernel_cutoff ht m w]
  have he : (fun p : ℝ × ℝ => p.1 * (if t < p.1 * p.2 ∧ t < p.1 * (1 - p.2) then
      gaussianWidthKernel m w (p.1 * p.2, p.1 * (1 - p.2)) else 0)) =ᵐ[
        (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))]
      gaussianWidthTailIntegrand t m w := by
    filter_upwards [gaussian_feynman_parameters] with p hp
    unfold gaussianWidthTailIntegrand
    simp only [gaussian_width_cutoff_iff hp.1 hp.2]
    split_ifs
    · exact gaussian_feynman_width_kernel hp.1
    · exact mul_zero _
  rw [integral_congr_ae he, integral_prod_symm _ (gaussian_width_tail_integrable ht hm hw)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hfun : (fun W => gaussianWidthTailIntegrand t m w (W, x)) =
      (Ioi (gaussianWmin t x)).indicator
        (fun W => Real.exp (-W * (m ^ 2 + x * (1 - x) * w)) / W) := by
    funext W
    simp only [gaussianWidthTailIntegrand, indicator, mem_Ioi]
  rw [hfun, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  rw [inter_eq_left.mpr (show Ioi (gaussianWmin t x) ⊆ Ioi (0 : ℝ) from
    fun W hW => (gaussian_remainder_scale_bounds ht.le hx).1.trans_lt hW)]

/-- Exact source eq:gaussian-W for the original normalized four-dimensional loop. -/
theorem gaussian_bubble_W {t m : ℝ} (ht : 0 < t) (hm : 0 < m) (P : ScalarMomentum) :
    gaussianBubbleEuclidean t m P =
      Real.exp (2 * t * m ^ 2) / (16 * Real.pi ^ 2) *
        ∫ x in Ioo (0 : ℝ) 1, ∫ W in Ioi (gaussianWmin t x),
          Real.exp (-W * (m ^ 2 + x * (1 - x) * ‖P‖ ^ 2)) / W := by
  rw [gaussian_bubble_width_representation ht hm P,
    gaussian_width_kernel_tail ht hm (sq_nonneg _)]

theorem exponentialIntegral_scaled_tail {b : ℝ} (hb : 0 < b) (c : ℝ) :
    (∫ W : ℝ in Ioi c, Real.exp (-W * b) / W) = exponentialIntegral (b * c) := by
  have hd := integral_comp_mul_left_Ioi (fun v : ℝ => Real.exp (-v) / v) c hb
  simp only [smul_eq_mul] at hd
  have he : (fun W : ℝ => Real.exp (-(b * W)) / (b * W)) =
      (fun W : ℝ => b⁻¹ * (Real.exp (-W * b) / W)) := by
    funext W
    rw [mul_comm b W]
    ring
  rw [he, integral_const_mul] at hd
  exact (mul_left_cancel₀ (inv_ne_zero hb.ne')) hd

theorem gaussian_width_tail_inner_E1 {t m w x : ℝ}
    (ht : 0 < t) (hm : 0 < m) (hw : 0 ≤ w) (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∫ W in Ioi (0 : ℝ), gaussianWidthTailIntegrand t m w (W, x)) =
      exponentialIntegral (gaussianWmin t x * (m ^ 2 + x * (1 - x) * w)) := by
  have hfun : (fun W => gaussianWidthTailIntegrand t m w (W, x)) =
      (Ioi (gaussianWmin t x)).indicator
        (fun W => Real.exp (-W * (m ^ 2 + x * (1 - x) * w)) / W) := by
    funext W
    simp only [gaussianWidthTailIntegrand, indicator, mem_Ioi]
  rw [hfun, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (show Ioi (gaussianWmin t x) ⊆ Ioi (0 : ℝ) from
      fun W hW => (gaussian_remainder_scale_bounds ht.le hx).1.trans_lt hW)]
  have hΔ : 0 < m ^ 2 + x * (1 - x) * w := by
    have hc : 0 ≤ x * (1 - x) * w :=
      mul_nonneg (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)) hw
    nlinarith [sq_pos_of_pos hm]
  rw [exponentialIntegral_scaled_tail hΔ, mul_comm (m ^ 2 + _)]

theorem gaussian_E1_euclidean_integrable {t m w : ℝ}
    (ht : 0 < t) (hm : 0 < m) (hw : 0 ≤ w) :
    IntegrableOn (fun x =>
      exponentialIntegral (gaussianWmin t x * (m ^ 2 + x * (1 - x) * w))) (Ioo (0 : ℝ) 1) := by
  apply (gaussian_width_tail_integrable ht hm hw).integral_prod_right.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact gaussian_width_tail_inner_E1 ht hm hw hx

theorem gaussian_bubble_E1_euclidean {t m : ℝ} (ht : 0 < t) (hm : 0 < m) (P : ScalarMomentum) :
    gaussianBubbleEuclidean t m P =
      Real.exp (2 * t * m ^ 2) / (16 * Real.pi ^ 2) *
        ∫ x in Ioo (0 : ℝ) 1,
          exponentialIntegral (gaussianWmin t x * (m ^ 2 + x * (1 - x) * ‖P‖ ^ 2)) := by
  rw [gaussian_bubble_W ht hm P]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have hΔ : 0 < m ^ 2 + x * (1 - x) * ‖P‖ ^ 2 := by
    have hc : 0 ≤ x * (1 - x) * ‖P‖ ^ 2 :=
      mul_nonneg (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)) (sq_nonneg _)
    nlinarith [sq_pos_of_pos hm]
  dsimp only
  rw [exponentialIntegral_scaled_tail hΔ, mul_comm (m ^ 2 + _)]

end UV
