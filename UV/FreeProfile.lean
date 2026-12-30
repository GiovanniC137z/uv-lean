import UV.FreeTip

/-! The free-slope profile and its derivative in proper radius. No endpoint regularity of the inverse has been imposed. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.FreeSlope
open UV.FreeSlopeTip WeightedRadialCurvatureSource WeightedRadialCurvature AbsoluteContinuity

variable {C r t u : ℝ}

def Q (C r : ℝ) := (r - 2*w C r/g C r)/(3*C)
def best (C r : ℝ) := if r=0 then 0 else 3*√C*g C r * Q C r
def tangent (C r : ℝ) := if r=0 then 0 else 3*√C*(-w C r^2/2*Q C r + 1/g C r)

theorem dQ (H : normal C) (hr : r∈Ioc (0:ℝ) 1) :
    HasDerivAt (Q C) (1/g C r^2) r := by
  have hp := g_pos H hr
  have hc := H.1
  apply (((hasDerivAt_id' r).fun_sub (((dw H hr).const_mul 2).fun_div
    (dg H hr) hp.ne')).div_const (3*C)).congr_deriv
  field_simp
  linarith only [g_sq H hr]

theorem dBest (H : normal C) (hr : r∈Ioc (0:ℝ) 1) :
    HasDerivAt (best C) (tangent C r) r := by
  have hp := g_pos H hr
  refine ((((dg H hr).const_mul (3*√C)).fun_mul (dQ H hr)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [tangent,if_neg hr.1.ne']
    field_simp
  filter_upwards [Ioi_mem_nhds hr.1] with z hz
  exact if_neg (ne_of_gt hz)

theorem dTangent (H : normal C) (hr : r∈Ioc (0:ℝ) 1) :
    HasDerivAt (tangent C) (w C r*best C r) r := by
  have hp := g_pos H hr
  have hv := (((dw H hr).pow 2).neg.div_const 2).fun_mul (dQ H hr)
  have hd := (hv.fun_add ((hasDerivAt_const r (1:ℝ)).fun_div (dg H hr) hp.ne')).const_mul (3*√C)
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [best,if_neg hr.1.ne']
    simp only [Pi.neg_apply,Pi.pow_apply]
    push_cast
    field_simp
    ring
  filter_upwards [Ioi_mem_nhds hr.1] with z hz
  exact if_neg (ne_of_gt hz)

theorem depth_pos (h : 0<C) (ht : 0<t) : 0<depth C t := by
  simpa [show depth C 0 = 0 by simp [depth]] using length_inc h ht

theorem best_param (H : normal C) (t : ℝ) (ht : 0<t) :
    best C (depth C t) = profile C t := by
  obtain ⟨hw,hg⟩ := at_depth H ht
  rw [best,if_neg (depth_pos H.1 ht).ne',profile,Q,hg,hw]
  congr 1
  have hp := speed_pos H.1 t
  have hc := H.1
  rw [show 2*(1/t^2)/(speed C t/t^3)=2*t/speed C t by field_simp,
    ←normalization_identity hc t]
  field_simp
  ring

theorem best_tip (H : normal C) :
    Tendsto (fun r => best C r/r^4) (𝓝[>] 0) (𝓝 (√C/56)) :=
  proper_radius_quartic_tip H.1 _ (best_param H)

theorem best_outer (H : normal C) : best C 1=1 := by
  have hc := H.1
  simp only [best,one_ne_zero,if_false,Q,(endpoints H).1,(endpoints H).2,mul_zero,
    zero_div,sub_zero]
  field_simp
  nlinarith only [Real.sq_sqrt hc.le]

end UV.FreeSlope
