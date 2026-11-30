import UV.WilsonWienerHeatDifference

/-! Cancellation of one axial frequency difference leaves an integrable
three-dimensional heat weight, at both endpoints of proper time. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set MeasureTheory Filter ContinueNormalHolonomy

def transverseHeatWeight (t : ℝ) := t*exp (-t)*(normalTheta t 0)^3

private theorem theta_nonneg (t : ℝ) : 0 ≤ normalTheta t 0 := tsum_nonneg (fun _ => (exp_pos _).le)

theorem transverse_weight_measurable : Measurable transverseHeatWeight := by
  have me (k : ℤ) : Measurable (fun t : ℝ => exp (-t*((k:ℝ)-0)^2)) := by fun_prop
  have h := (Measurable.nnreal_tsum (fun k => (me k).real_toNNReal)).coe_nnreal_real
  have theta : Measurable (fun t : ℝ => normalTheta t 0) := by
    convert h using 1
    funext t; simp only [normalTheta,NNReal.coe_tsum,Real.coe_toNNReal _ (exp_pos _).le]
  exact (measurable_id.mul measurable_id.neg.exp).mul (theta.pow_const 3)

theorem transverse_weight_nonneg {t : ℝ} (ht : 0≤t) : 0≤transverseHeatWeight t :=
  mul_nonneg (mul_nonneg ht (exp_pos _).le) (pow_nonneg (theta_nonneg t) _)

theorem transverse_weight_integrable : IntegrableOn transverseHeatWeight (Ioi 0) := by
  let C := normalTheta 1 0
  have early : IntegrableOn (fun t : ℝ => t^(-(1/2):ℝ)*exp (-t)) (Ioi 0) := by
    simpa only [rpow_one] using integrableOn_rpow_mul_exp_neg_rpow (p:=1) (s:= -(1/2)) (by norm_num) le_rfl
  have late : IntegrableOn (fun t : ℝ => t*exp (-t)) (Ioi 0) := by
    simpa only [rpow_one] using integrableOn_rpow_mul_exp_neg_rpow (p:=1) (s:=1) (by norm_num) le_rfl
  apply ((early.const_mul ((√π*C)^3)).add (late.const_mul (C^3))).mono' transverse_weight_measurable.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0<t at ht
  rw [Real.norm_of_nonneg (transverse_weight_nonneg ht.le)]
  change t*exp (-t)*(normalTheta t 0)^3 ≤ (√π*C)^3*(t^(-(1/2):ℝ)*exp (-t)) + C^3*(t*exp (-t))
  have hC : 0≤C := theta_nonneg _
  by_cases small : t≤1
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    have bound := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (theta_nonneg t) ((contact_theta_small ht small).2) 3)
      (show 0≤t*exp (-t) by positivity)
    apply bound.trans_eq
    rw [sqrt_div pi_pos.le,Real.rpow_neg ht.le,←sqrt_eq_rpow]
    have st := sq_sqrt ht.le
    change t*exp (-t)*(√π/√t*C)^3=(√π*C)^3*((√t)⁻¹*exp (-t))
    calc
      _ = (√t)^2*exp (-t)*(√π/√t*C)^3 := congrArg (fun z => z*exp (-t)*(√π/√t*C)^3) st.symm
      _ = _ := by field_simp [(sqrt_pos.mpr ht).ne']
  · apply le_trans _ (le_add_of_nonneg_left (by positivity))
    have big : 1≤t := (lt_of_not_ge small).le
    have base : Summable (fun n : ℤ => exp (-(1:ℝ)*(n:ℝ)^2)) := by
      simpa only [neg_mul] using ExtendNativeHolonomy.normalWinding_gaussian_summable zero_lt_one
    have sum : Summable (fun n : ℤ => exp (-t*(n:ℝ)^2)) := by
      simpa only [neg_mul] using ExtendNativeHolonomy.normalWinding_gaussian_summable ht
    have bd : normalTheta t 0≤C := by
      simp only [C,normalTheta,sub_zero]
      exact sum.tsum_le_tsum (fun n => exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg big) (sq_nonneg _))) base
    rw [mul_comm (C^3)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (theta_nonneg _) bd 3) (by positivity)

end UV.WilsonWiener
