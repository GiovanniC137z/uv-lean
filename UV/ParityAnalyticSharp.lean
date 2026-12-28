import UV.ParityFinishOptical

/-! Sharp logarithmic intervals for arbitrary positive anchors.
The signed density need only be measurable and uniformly bounded. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

def sharp (b : ℝ → ℝ) (x y : ℝ) := ∫ t in x..y,b t/t
variable {b : ℝ → ℝ} {M x y z : ℝ} (hb : Measurable b) (hm : ∀ v,|b v|≤M)
  (hx : 0<x) (hy : 0<y)
include hb hm hx hy

theorem sharp_int : IntervalIntegrable (fun t => b t/t) volume x y := by
  have h : ContinuousOn (fun t : ℝ => M*t⁻¹) (uIcc x y) := by
    refine continuousOn_const.mul (continuousOn_id.inv₀ fun t ht => ?_)
    exact ((lt_min hx hy).trans_le ht.1).ne'
  apply IntervalIntegrable.mono_fun h.intervalIntegrable (by
    exact (hb.div measurable_id).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  have ht' := (lt_min hx hy).trans ht.1
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_of_pos ht',abs_of_nonneg
    (mul_nonneg ((abs_nonneg _).trans (hm 0)) (inv_nonneg.mpr ht'.le)),←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hm _) ht'.le

omit hb in
theorem sharp_asc (h : x≤y) : |sharp b x y|≤M*Real.log (y/x) := by
  have hi := (show ContinuousOn (fun t : ℝ => t⁻¹) (uIcc x y) from
    continuousOn_id.inv₀ fun t ht => ((lt_min hx hy).trans_le ht.1).ne').intervalIntegrable
      (μ:=volume)
  rw [sharp,←Real.norm_eq_abs,intervalIntegral.integral_of_le h,←integral_inv_of_pos hx hy,
    intervalIntegral.integral_of_le h,←integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.1.const_mul M) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hu := hx.trans ht.1
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hu,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hm _) hu.le

omit hb in
theorem sharp_bound : |sharp b x y|≤M*|Real.log (y/x)| := by
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (Real.log_nonneg ((one_le_div hx).mpr h))]
    exact sharp_asc hm hx hy h
  have hs : sharp b x y= -sharp b y x := intervalIntegral.integral_symm _ _
  rw [hs,abs_neg,←abs_neg (Real.log (y/x)),←Real.log_inv,inv_div,abs_of_nonneg (Real.log_nonneg ((one_le_div hy).mpr h))]
  exact sharp_asc hm hy hx h

theorem sharp_add (hz : 0<z) : sharp b x y+sharp b y z=sharp b x z :=
  intervalIntegral.integral_add_adjacent_intervals
    (sharp_int hb hm hx hy) (sharp_int hb hm hy hz)

end UV.ParityFinish
