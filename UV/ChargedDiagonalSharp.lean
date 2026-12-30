import UV.ChargedHeatSmoothing

/-! Combining survival on one half with smoothing on the other gives
a uniform short-time power simultaneously with the charged tip decay. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
namespace UV.ChargedSurvival

variable {J : AngularCharge} (b : ChargedBasis J) {t r s : ℝ}

theorem uniform_kernel (ht : 0<t) (hr : r∈Ioc 0 1) (hs : s∈Ioc 0 1) :
    (data b).heatKernel t r s ≤ 4/√t := by
  have hh := (data b).heatKernel_nonnegative ht
  have h := (le_abs_self _).trans (heat_cauchy (data b) ht r s)
  apply h.trans
  exact (sqrt_le_sqrt (mul_le_mul (smoothing_diagonal b ht hr)
    (smoothing_diagonal b ht hs) (hh s hs s hs) (by positivity))).trans_eq
      (by rw [←sq,sqrt_sq (by positivity)])

theorem diagonal_survival (ht : 0<t) (hr : r∈Ioc 0 1) :
    (data b).heatKernel (t+t) r r ≤ (4/√t)*survival (data b) t r := by
  let d := data b
  have hc : Continuous (d.heatKernel t r) :=
    (d.heatKernel_continuous ht).comp (f:=fun x : ℝ => (r,x)) (continuous_const.prodMk continuous_id)
  have hi : Integrable (d.heatKernel t r) radialMeasure :=
    hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [compose _ ht ht,survival,←integral_const_mul]
  apply integral_mono_of_nonneg _ (hi.const_mul _) _
  · filter_upwards [ae_restrict_mem (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with x hx
    exact mul_nonneg (d.heatKernel_nonnegative ht r hr x hx)
      (d.heatKernel_nonnegative ht x hx r hr)
  filter_upwards [ae_restrict_mem (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with x hx
  exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right (uniform_kernel b ht hx hr)
    (d.heatKernel_nonnegative ht r hr x hx))

theorem two_scale_diagonal (ht : 0<t) (hr : r∈Ioc 0 1) :
    (data b).heatKernel t r r ≤ (8/√t) *
      (exp (-(t*((J:ℤ):ℝ)^2)/(512*r^8)) + exp (-|((J:ℤ):ℝ)|/(16*r^3))) := by
  have h := diagonal_survival b (half_pos ht) hr
  rw [add_halves] at h
  have he := (both b (half_pos ht) hr).2
  rw [show -(t/2*((J:ℤ):ℝ)^2)/(256*r^8)=-(t*((J:ℤ):ℝ)^2)/(512*r^8) by ring] at he
  refine h.trans (mul_le_mul ?_ he ?_ (by positivity))
  · rw [div_le_div_iff₀ (sqrt_pos.mpr (half_pos ht)) (sqrt_pos.mpr ht)]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,sq_sqrt ht.le,sq_sqrt (half_pos ht).le]
    linarith
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with x hx
  exact (data b).heatKernel_nonnegative (half_pos ht) r hr x hx

end UV.ChargedSurvival
