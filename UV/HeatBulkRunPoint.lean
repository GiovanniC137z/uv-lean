import UV.HeatBulkRunJoint

/-! The matched position detectors form a continuous, uniformly bounded family in the product of the sequence space and the limit Hilbert space. -/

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
open Detector PhotonLimit
open scoped Classical
namespace Model.Run
variable {M:Model} {t:ℕ→Box} (G:M.Run t)
open scoped BoundedContinuousFunction
open BoundedContinuousFunction

variable (v:V)
def steps (t:ℕ→Box) (v x:V):ℕ→ᵇInput:=mkOfBound
  ⟨fun n=>point (t n).pos x v,continuous_of_discreteTopology⟩ (size*‖v‖+size*‖v‖)
  fun i j=>(dist_le_norm_add_norm ..).trans (add_le_add (norm_point (t i).pos (t i).big ..)
    (norm_point (t j).pos (t j).big ..))
def traj (v x:V):Joint G.P:=(steps t v x,G.X x v)
theorem stamped (x:V):G.traj v x∈G.bond:=G.reads _ _

theorem steps_norm (x:V):‖steps t v x‖≤size*‖v‖:=
  (BoundedContinuousFunction.norm_le (mul_nonneg size_nn (norm_nonneg _))).mpr
    fun n=>norm_point (t n).pos (t n).big x v

theorem steps_ct :Continuous (steps t v):=by
  apply LipschitzWith.continuous (K:=⟨size*‖v‖,mul_nonneg size_nn (norm_nonneg _)⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have:=size_nn
  apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
  intro n
  exact (point_dist (t n).pos (t n).big x y v).trans_eq (by dsimp;ring)

theorem x_norm (x:V):‖G.X x v‖≤M.price*‖v‖:=
  le_of_tendsto' (G.reads x v).tracks.size fun n=>M.at_bound (t n) _ _

theorem x_ct:Continuous (fun x=>G.X x v):=by
  apply LipschitzWith.continuous (K:=⟨M.price*‖v‖,mul_nonneg M.price_nn (norm_nonneg _)⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  refine le_of_tendsto' ((G.reads x v).distance (G.reads y v)) fun n=>?_
  refine (M.at_dist (t n) x y v v).trans_eq ?_
  dsimp
  rw [dist_self];ring

theorem traj_ct:Continuous (G.traj v):=(steps_ct v).prodMk (G.x_ct v)
theorem traj_norm (x:V):‖G.traj v x‖≤max (size*‖v‖) (M.price*‖v‖):=
  max_le_max (steps_norm v _) (G.x_norm v x)

end Model.Run
end Volume
end UV.HeatBulk
