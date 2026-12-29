import UV.HeatBulkQuarter

/-! Sharp phase estimates with the physical momentum in every direction, retaining the square-root-two real-wave normalization. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume
open Lattice Action PhotonLimit
open scoped Classical
namespace Detector
variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)
variable (k:MeanZeroMode) (x y v w:V)

theorem shape_size (R:ℝ):|shape R k x|≤√2:=by
  rw [shape_read]
  have h:0≤√(2:ℝ):=by positivity
  split
  · rw [abs_mul,abs_of_nonneg h]
    exact mul_le_of_le_one_right h (Real.abs_cos_le_one _)
  rw [abs_mul,abs_neg,abs_of_nonneg h]
  exact mul_le_of_le_one_right h (Real.abs_sin_le_one _)

theorem shift_cos (a b:ℝ):|Real.cos a-Real.cos b|≤|a-b|:=by
  rw [Real.cos_sub_cos,abs_mul,abs_mul,abs_neg]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
    (Real.abs_sin_le_abs) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)]
  ring
theorem shift_sin (a b:ℝ):|Real.sin a-Real.sin b|≤|a-b|:=by
  rw [Real.sin_sub_sin,abs_mul,abs_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs) (abs_nonneg _))
    (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)]
  ring

theorem shape_dist (R:ℝ):|shape R k x-shape R k y|≤√2*(‖momentum R k‖*dist x y):=by
  have b:|phaseLinear k (R⁻¹ • x)-phaseLinear k (R⁻¹ • y)|≤‖momentum R k‖*dist x y:=by
    change |turn R x k-turn R y k|≤_
    rw [turn_inner,turn_inner,←inner_sub_right,dist_eq_norm]
    exact abs_real_inner_le_norm ..
  rw [shape_read,shape_read]
  split
  · rw [←mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((shift_cos ..).trans b) (by positivity)
  rw [←mul_sub,abs_mul,abs_neg,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((shift_sin ..).trans b) (by positivity)

end Detector
end Volume
end UV.HeatBulk
