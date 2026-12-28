import UV.ParityAnalyticBand

/-! The difference between the sharp logarithmic intervals is bounded
independently of their upper end. The coefficient is exactly the
integral of u(1−u) divided by twice pi squared. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {b : ℝ → ℝ} {M A B R : ℝ}
  (hb : Measurable b) (hm : ∀ v,|b v|≤M) (hA : 0<A) (hB : 0<B) (hR : A≤R)
include hb hm hA hB hR

theorem average_error :
    |sharp (parityPhaseCut b) A R-sharp b B R/6|≤loss M A B := by
  obtain ⟨hi,he⟩ := band hb hm hA hR
  have hf : (∫ u in Ioo 0 1,parityFeynman u)=(1:ℝ)/6 := by
    rw [feynman_interval 0 1 zero_le_one];norm_num
  have hu : IntegrableOn parityFeynman (Ioo 0 1) :=
    Integrable.of_integral_ne_zero (by rw [hf];norm_num)
  rw [he,show sharp b B R/6=(∫ u in Ioo 0 1,parityFeynman u)*sharp b B R by rw [hf];ring,
    ←integral_mul_const,←integral_sub hi (hu.mul_const _),←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=loss M A B) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs]
    exact fraction_shift (parity_feynman_bounds hu).1 (parity_feynman_bounds hu).2 hb hm
      hA hB (hA.trans_le hR)
  simp [Real.volume_real_Ioo]

theorem sharp_average :
    |(∫ S in A..R,(parityPhaseCut b S/(2*Real.pi^2))/S)-
      sharp b B R/(12*Real.pi^2)| ≤ loss M A B/(2*Real.pi^2) := by
  have he (S : ℝ) : parityPhaseCut b S/(2*Real.pi^2)/S=
      parityPhaseCut b S/S/(2*Real.pi^2) := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_div,show sharp b B R/(12*Real.pi^2)=
    sharp b B R/6/(2*Real.pi^2) by ring,←sub_div,abs_div,abs_of_pos (by positivity : 0<2*Real.pi^2)]
  exact div_le_div_of_nonneg_right (average_error hb hm hA hB hR) (by positivity)

end UV.ParityFinish
