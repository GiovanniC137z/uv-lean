import UV.ZeroKuboPhysicalModes
import UV.HeatBulkStrength
import UV.RelativisticFlightTowerSum
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Four-dimensional interpolation on the physical signed torus modes, with their actual momentum and no zero-mode contribution. -/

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
open UV.OpticalMoment.Model.Tower
namespace Lattice

def mesh (R:ℝ) (_:Fin 4):=1/R
def snap (R:ℝ):V→V:=Grid.chosen (mesh R) 0
abbrev Site:=TorusMode
def mark (R:ℝ) (i:Site):=Grid.point (mesh R) 0 i

theorem mark_mode (R:ℝ) (k:MeanZeroMode):mark R k.val=momentum R k:=by
  ext i
  simp [mark,Grid.point,momentum,phaseVector,mesh]
theorem mark_zero (R:ℝ):mark R 0=0:=by
  ext j
  simp [mark,Grid.point]
theorem positive {R:ℝ} (h:0<R):∀ i,0<mesh R i:=fun _=>one_div_pos.mpr h
theorem snap_m (R:ℝ):Measurable (snap R):=Grid.chosen_m _ _
theorem nearby {R:ℝ} (h:0<R) (q:V):‖q-snap R q‖≤4*(1/R):=by
  simpa [mesh,snap] using Grid.near (positive h) 0 q

theorem snap_limit (q:V):Tendsto (fun R=>snap R q) atTop (𝓝 q):=by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg) ?_
    (show Tendsto (fun R:ℝ=>4*(1/R)) atTop (𝓝 0) from by
      simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul 4)
  filter_upwards [eventually_gt_atTop 0] with R h
  rw [dist_comm,dist_eq_norm]
  exact nearby h q

theorem bounded_gap {R:ℝ} (h:0<R) (q:V) (u:snap R q≠0):
    ‖q‖≤5*‖snap R q‖:=by
  let i:=Grid.tag (mesh R) 0 q
  have e:i≠0:=fun b=>u ((congrArg (mark R) b).trans (mark_zero _))
  have a:1/R≤‖snap R q‖:=by
    change 1/R≤‖mark R i‖
    rw [mark_mode R ⟨i,e⟩]
    exact momentum_gap h _
  linarith [nearby h q,norm_sub_norm_le q (snap R q)]

end Lattice
end Volume
end UV.HeatBulk
