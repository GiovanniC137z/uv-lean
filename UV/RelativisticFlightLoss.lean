import UV.RelativisticFlightScale

/-! Exact positive-axis integral for the inverse lapse variable. This yields the massive square-root exponent by subtraction. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {m v:ℝ}

theorem weighted_int (hm:0<m):
    IntegrableOn (fun v:ℝ=>survival m v/v^2) (Ioi 0):=by
  have k:=weighted_integral hm
  apply Integrable.of_integral_ne_zero
  rw [k];positivity

theorem defect_slope (m:ℝ) (hv:0<v):
    HasDerivAt (fun x=>x*loss m x)
      (loss m v-2*m^2*(survival m v/v^2)) v:=by
  have a:=(((((hasDerivAt_const v m).div (hasDerivAt_id' v) hv.ne').pow 2).neg.exp).const_sub 1)
  convert (hasDerivAt_id' v).mul a using 1
  simp only [loss,survival,Pi.neg_apply,Pi.pow_apply,Pi.div_apply]
  norm_num
  field_simp
  ring

theorem deficit (hm:0<m):
    (∫ v in Ioi 0,loss m v)=m*√π:=by
  let g (v:ℝ):=v*loss m v
  have c:ContinuousWithinAt g (Ici 0) 0:=by
    unfold ContinuousWithinAt
    have r:g 0=0:=zero_mul _
    rw [r]
    have a:Tendsto (fun x:ℝ=>‖x‖) (𝓝[Ici 0] 0) (𝓝 0):=by
      simpa using (continuous_norm.continuousWithinAt (x:=(0:ℝ)) (s:=Ici 0)).tendsto
    apply squeeze_zero_norm' _ a
    · filter_upwards with x
      rw [show g x=x*loss m x from rfl,norm_mul,Real.norm_of_nonneg (loss_nn ..)]
      exact mul_le_of_le_one_right (norm_nonneg _) (loss_le ..)
  have u:Tendsto g atTop (𝓝 0):=by
    have k:Tendsto (fun x:ℝ=>m^2*x⁻¹) atTop (𝓝 0):=by
      simpa only [mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (m^2)
    apply squeeze_zero_norm' _ k
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg hx.le (loss_nn ..))]
    exact (mul_le_mul_of_nonneg_left (loss_sq ..) hx.le).trans_eq (by field_simp)
  have a:=loss_integrable m
  have b:IntegrableOn (fun v:ℝ=>2*m^2*(survival m v/v^2)) (Ioi 0):=(weighted_int hm).const_mul _
  have t:=integral_Ioi_of_hasDerivAt_of_tendsto (f:=g)
    (f':=fun v=>loss m v-2*m^2*(survival m v/v^2)) c (fun _ h=>defect_slope m h) (a.sub b) u
  rw [integral_sub a b,integral_const_mul,weighted_integral hm,show g 0=0 from zero_mul _] at t
  field_simp at t
  linarith


end UV.Flight
