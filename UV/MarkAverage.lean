import UV.MarkDenominator

/-! The normalized ratio and uniform estimates on the threshold interval. The upper bound is useful for testing even an infinite threshold moment. -/
noncomputable section
namespace UV.MarkThreshold
open MeasureTheory Real Set Filter UV.MeasuredFinish UV.DiracTransfer
open scoped Topology ENNReal
variable {t : ℝ}


variable {v : ℝ}
def num (t v : ℝ) := w t v * ballMark (√v)^2

theorem den_pos (ht : 1<t) : 0<den t := by
  have hp : 0<t := by linarith
  have hs := sub_pos.mpr ((div_lt_one hp).mpr ht)
  rw [(denominator ht).2]
  positivity

theorem normed_ratio (ht : 1<t) :
    R t = 3/(4*t^2*√(1-1/t)*(1+1/(2*t))) *
      ∫ v in Ioc 0 (t-1),(1+v)*ballMark (√v)^2 / √(1-(1+v)/t) := by
  have he (v : ℝ) : w t v*ballMark (√v)^2 = (1+v)*ballMark (√v)^2/√(1-(1+v)/t) := by
    rw [w,div_mul_eq_mul_div]
  simp only [R,(denominator ht).2,he]
  rw [div_div_eq_mul_div,mul_comm (3/_),mul_div_assoc]

theorem mark_le (x : ℝ) : ballMark x ^2≤1 := by
  have h : |ballMark x|≤1 :=
    (Complex.abs_re_le_norm _).trans (normal_shell_characteristic_le_one _)
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2

theorem num_le (hv : 0≤v) : num t v ≤ w t v :=
  mul_le_of_le_one_right (w_nonneg _ _ hv) (mark_le _)

theorem num_nonneg (hv : 0≤v) : 0 ≤ num t v := mul_nonneg (w_nonneg _ _ hv) (sq_nonneg _)

theorem num_int (ht : 1<t) : IntegrableOn (num t) (Ioc 0 (t-1)) := by
  have hc : Continuous ballMark := by
    rw [show ballMark = fun v : ℝ => (RestShell.cosineLaw v).re from
      funext fun v => by rw [RestShell.cosineLaw_real,Complex.ofReal_re]]
    exact Complex.continuous_re.comp (RestShell.cosineLaw_entire.continuous.comp Complex.continuous_ofReal)
  refine ((denominator ht).1).mono' (by apply Measurable.aestronglyMeasurable;unfold num w; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  rw [Real.norm_of_nonneg (num_nonneg hv.1.le)]
  exact num_le hv.1.le

theorem ratio_le (ht : 1<t) : R t≤1 := by
  apply (div_le_one (den_pos ht)).mpr
  apply integral_mono_ae (num_int ht) (denominator ht).1
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv using num_le hv.1.le

theorem ratio_low (ht : 1<t) (hu : t≤16) : 1/t^2 ≤ R t := by
  have hp : 0<t := by linarith
  apply (le_div_iff₀ (den_pos ht)).mpr
  rw [den,←integral_const_mul]
  apply integral_mono_ae ((denominator ht).1.const_mul _) (num_int ht)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  have hl : 1/t ≤ ballMark (√v) := by
    apply le_trans _ (mark_lower _)
    rw [sq_sqrt hv.1.le]
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_le_mul_of_nonneg_right hv.2 hp.le]
  rw [mul_comm,num,←one_pow 2,←div_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2) (w_nonneg _ _ hv.1.le)

end UV.MarkThreshold
