import UV.HeatBulkDetectorPhase
import UV.HeatBulkDetectorWall

/-! The square-summable Maxwell packet for a smoothed position detector. Its box-wise Fourier series also converges absolutely in the source space. -/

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

def packet (hr:0<R) (x v:V) (k:MeanZeroMode):=
  (factor hr k*shape R k x) • transverse k v
def point (hr:0<R) (x v:V):Input:=∑' j,wire j (packet hr x v j)

theorem packet_le:‖packet hr x v k‖≤wall hr k*‖v‖:=by
  have f:=factor_pos hr k
  rw [packet,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos f,wall]
  have s:=mul_le_mul_of_nonneg_left (shape_size k x R) f.le
  exact mul_le_mul (s.trans (le_mul_of_one_le_right (by positivity) (by simp))) (norm_transverse k v)
    (norm_nonneg _) (by positivity)

theorem packet_dist:‖packet hr x v k-packet hr y v k‖≤wall hr k*(dist x y*‖v‖):=by
  have f:=factor_pos hr k
  rw [packet,packet,←sub_smul,←mul_sub,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos f]
  have b:=mul_le_mul_of_nonneg_left (shape_dist k x y R) f.le
  rw [←mul_assoc (wall hr k)]
  apply mul_le_mul _ (norm_transverse k v) (norm_nonneg _) (mul_nonneg (wall_pos hr k).le dist_nonneg)
  refine b.trans ?_
  rw [←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) (by positivity)) dist_nonneg

include hR in
theorem point_sum :HasSum (fun j=>wire j (packet hr x v j)) (point hr x v):=by
  apply Summable.hasSum
  apply Summable.of_norm_bounded ((sum_wall hr hR).mul_right ‖v‖)
  intro j
  rw [wire_norm]
  exact packet_le hr j x v

end Detector
end Volume
end UV.HeatBulk
