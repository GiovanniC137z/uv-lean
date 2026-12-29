import UV.HeatBulkDetectorParseval
import UV.HeatBulkDetectorPacket

/-! Square-sum control makes the smoothed linear measurement uniformly Lipschitz as a function of position in the free Hilbert space. -/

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

def size:=√total
theorem size_nn:0≤size:=Real.sqrt_nonneg _

include hR

theorem norm_point:‖point hr x v‖≤size*‖v‖:=by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg size_nn (norm_nonneg _))).mp
  rw [mul_pow,size,Real.sq_sqrt total_nn]
  exact controlled (point_sum hr hR x v) (walls hr hR) (fun j=>packet_le hr j x v)

theorem point_dist:dist (point hr x v) (point hr y v)≤size*(dist x y*‖v‖):=by
  rw [dist_eq_norm]
  have t:=size_nn
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,size,Real.sq_sqrt total_nn]
  have b:HasSum (fun j=>wire j (packet hr x v j-packet hr y v j)) (point hr x v-point hr y v):=by
    simp only [map_sub]
    exact (point_sum hr hR x v).sub (point_sum hr hR y v)
  exact controlled b (walls hr hR) (fun j=>packet_dist hr j x y v)

theorem point_sub:point hr x v-point hr x w=point hr x (v-w):=by
  exact ((point_sum hr hR x v).sub (point_sum hr hR x w)).unique
    ((point_sum hr hR x (v-w)).congr_fun (fun j=>by simp [packet,map_sub,smul_sub]))

theorem joint_dist:dist (point hr x v) (point hr y w)≤size*(dist x y*‖v‖+dist v w):=by
  refine (dist_triangle _ (point hr y v) _).trans ?_
  rw [mul_add]
  apply add_le_add (point_dist hr hR x y v)
  rw [dist_eq_norm,point_sub hr hR,dist_eq_norm]
  exact norm_point hr hR y _

theorem point_cont:Continuous (fun x=>point hr x v):=by
  refine (LipschitzWith.of_dist_le_mul (K:=⟨size*‖v‖,mul_nonneg size_nn (norm_nonneg _)⟩) ?_).continuous
  intro x y
  exact (point_dist hr hR x y v).trans_eq (by dsimp;ring)

theorem comparison (p:weak a hm e<1):
    Maxwell (density hr hR ha m e).law (weak a hm e) (photon hr hR ha m e):=
  fun u=>⟨zero_mean hr hR ha e u,between hr hR ha hm e u p⟩

end Detector
end Volume
end UV.HeatBulk
