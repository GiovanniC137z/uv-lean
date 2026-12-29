import UV.PhotonLimitEnvelope

/-! Lower-corner interpolation on the reciprocal torus lattice. At the omitted zero site we assign no photon contribution. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
open UV.OpticalMoment.Model.Tower
namespace Mesh


def mesh (R:ℝ) (_:Fin 3):=1/R
def snap (R:ℝ):Spatial→Spatial:=Grid.chosen (mesh R) 0
abbrev Site:=OrderedHopWinding
def mark (R:ℝ) (i:Site):=Grid.point (mesh R) 0 i

theorem mark_eq (R:ℝ) (i:Site):mark R i=orderedTorusMomentum (mesh R) i:=by
  ext j
  simp [mark,Grid.point,orderedTorusMomentum]

theorem mark_mode (R:ℝ) (k:Mode):mark R k.val=p R k:=mark_eq ..
theorem mark_zero (R:ℝ):mark R 0=0:=by
  ext j
  simp [mark,Grid.point]
theorem positive {R:ℝ} (h:0<R):∀ i,0<mesh R i:=fun _=>one_div_pos.mpr h
theorem snap_m (R:ℝ):Measurable (snap R):=Grid.chosen_m _ _
theorem nearby {R:ℝ} (h:0<R) (q:Spatial):‖q-snap R q‖≤3*(1/R):=by
  simpa [mesh,snap] using Grid.near (positive h) 0 q

theorem snap_limit (q:Spatial):Tendsto (fun R=>snap R q) atTop (𝓝 q):=by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg) ?_
    (show Tendsto (fun R:ℝ=>3*(1/R)) atTop (𝓝 0) from by
      simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul 3)
  filter_upwards [eventually_gt_atTop 0] with R h
  rw [dist_comm,dist_eq_norm]
  exact nearby h q

theorem bounded_gap {R:ℝ} (h:0<R) (q:Spatial) (u:snap R q≠0):
    ‖q‖≤4*‖snap R q‖:=by
  let i:=Grid.tag (mesh R) 0 q
  have e:i≠0:=fun b=>u ((congrArg (mark R) b).trans (mark_zero _))
  have a:1/R≤‖snap R q‖:=by
    change 1/R≤‖mark R i‖
    rw [mark_mode R ⟨i,e⟩]
    exact freq_gap h _
  linarith [nearby h q,norm_sub_norm_le q (snap R q)]

end Mesh
end Cell
end UV.PhotonLimit
