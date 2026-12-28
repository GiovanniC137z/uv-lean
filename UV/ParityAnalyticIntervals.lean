import UV.ParityAnalyticSharp

/-! At each fixed fraction the two endpoint changes have bounded
cost after multiplication by h. The bound also covers fractions
arbitrarily close to zero. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {h M A B R : ℝ} (hh : 0<h) (h1 : h≤1)

include hh h1 in
theorem fraction_log : h*|Real.log (1/h)|≤1 := by
  rw [abs_of_nonneg (Real.log_nonneg ((one_le_div hh).mpr h1))]
  have ht := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.mpr hh)) hh.le
  rw [mul_sub,mul_one,mul_one_div,div_self hh.ne'] at ht
  linarith

theorem dilation_sharp (b : ℝ → ℝ) (hh : 0<h) (A R : ℝ) :
    (∫ S in A..R,h*b (h*S)/S)=h*sharp b (h*A) (h*R) := by
  rw [sharp,←intervalIntegral.smul_integral_comp_mul_left (fun v => b v/v),
    smul_eq_mul,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro S _
  by_cases hs : S=0
  · simp [hs]
  field_simp

variable {b : ℝ → ℝ} (hb : Measurable b) (hm : ∀ v,|b v|≤M)
  (hA : 0<A) (hB : 0<B) (hR : 0<R)

include hb hm hh h1 hR in
theorem fraction_tip :
    |h*sharp b (h*R) R|≤M := by
  have hp : 0≤M := (abs_nonneg _).trans (hm 0)
  rw [abs_mul,abs_of_pos hh]
  refine (mul_le_mul_of_nonneg_left (sharp_bound hb hm (mul_pos hh hR) hR) hh.le).trans ?_
  rw [show R/(h*R)=1/h by field_simp,mul_left_comm]
  exact mul_le_of_le_one_right hp (fraction_log hh h1)

def loss (M A B : ℝ) := M*(2+|Real.log (A/B)|)

include hb hm hh h1 hA hB hR in
theorem fraction_shift :
    |h*sharp b (h*A) (h*R)-h*sharp b B R|≤loss M A B := by
  have hp : 0≤M := (abs_nonneg _).trans (hm 0)
  have hAB : |h*sharp b B A|≤M*|Real.log (A/B)| := by
    rw [abs_mul,abs_of_pos hh]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (sharp_bound hb hm hB hA)
  have he : h*sharp b (h*A) (h*R)-h*sharp b B R=
      h*sharp b (h*A) A-h*sharp b (h*R) R-h*sharp b B A := by
    linear_combination h*sharp_add hb hm (mul_pos hh hA) (mul_pos hh hR) hR -
      h*sharp_add hb hm (mul_pos hh hA) hA hR + h*sharp_add hb hm hB hA hR
  rw [he,loss]
  refine (abs_sub ..).trans ?_
  linarith [abs_sub (h*sharp b (h*A) A) (h*sharp b (h*R) R),
    fraction_tip hh h1 hb hm hA,fraction_tip hh h1 hb hm hR]

end UV.ParityFinish
