import UV.ZeroKuboPeriod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! The root gauge is a smooth periodic replacement for a linear primitive. It removes constant slopes locally while respecting the holonomy of winding links. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open Real
variable {R : ℝ} (hr : 0<R)

theorem cos_distance (x : ℝ) : |cos x-1| ≤ |x| := by
  have h (t : ℝ) : HasDerivAt (fun u => cos (u*x)) (-sin (t*x)*(1*x)) t :=
    ((hasDerivAt_id' t).mul_const x).cos
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f:=fun t => cos (t*x)) (f':=fun t => -sin (t*x)*(1*x))
    (C:=|x|) (fun t _ => (h t).hasDerivWithinAt)
    (fun t _ => by
      rw [Real.norm_eq_abs,abs_mul,abs_neg,one_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))
  simpa only [zero_mul,one_mul,cos_zero,Real.norm_eq_abs] using hh

include hr
theorem component_price (d z : ℝ) :
    |z-(R*sin ((d+z)/R)-R*sin (d/R))| ≤ |z| *((|d|+|z|)/R) := by
  let f := fun t : ℝ => t*z-R*sin ((d+t*z)/R)
  let g := fun t : ℝ => z*(1-cos ((d+t*z)/R))
  have h (t : ℝ) : HasDerivAt f (g t) t := by
    have ht := (hasDerivAt_id' t).mul_const z
    have he := ht.sub ((((ht.const_add d).div_const R).sin).const_mul R)
    convert he using 1
    unfold g
    field_simp
  have hh : ‖f 1-f 0‖ ≤ |z| *((|d|+|z|)/R) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f':=g) (fun t _ => (h t).hasDerivWithinAt) ?_
    intro t ht
    unfold g
    rw [Real.norm_eq_abs,abs_mul,abs_sub_comm]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (cos_distance _).trans
    rw [abs_div,abs_of_pos hr]
    apply div_le_div_of_nonneg_right _ hr.le
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg ht.1]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) ht.2.le)
  rw [Real.norm_eq_abs] at hh
  convert hh using 2
  unfold f
  ring_nf

end UV.SlabPhoton.Periodic
