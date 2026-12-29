import UV.PhotonLimitSection

/-! Continuity and uniform bounds of the interacting realization. Uniformity holds at all real positions and times for fixed Euclidean polarization. -/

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
open Parameters Mesh
namespace Family
variable {P:Parameters} {C q:ℝ} (G:Family P C q)


open BoundedContinuousFunction
def trajectory (z:Probe):Joint G.law:=(G.series z,G.X z)

theorem stamped (z:Probe):G.trajectory z∈G.bond:=G.reads z

theorem measured {u:Joint G.law} (h:u∈G.bond):
    G.chain.Match (fun i=>(G.D i).A (u.1 i)) u.2:=h

theorem distance (x y:Probe):
    dist (G.X x) (G.X y)≤slope (δ C q)*dist (G.series x) (G.series y):=by
  refine le_of_tendsto' ((G.reads x).distance (G.reads y)) (fun n=>?_ )
  exact ((G.cmp n).dist (f:=(G.D n).A.toLinearMap) G.small ((G.S n).sample x)
    ((G.S n).sample y)).trans (mul_le_mul_of_nonneg_left (dist_coe_le_dist (f:=G.series x) (g:=G.series y) n) (slope_pos G.small).le)
theorem field_ct:Continuous G.X:=by
  refine continuous_iff_continuousAt.mpr fun x=>?_
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have b:=((G.series_cont.tendsto x).dist (tendsto_const_nhds (x:=G.series x))).const_mul
    (slope (δ C q))
  rw [dist_self,mul_zero] at b
  exact squeeze_zero (fun _=>dist_nonneg) (fun y=>G.distance y x) b
theorem trajectory_ct:Continuous G.trajectory:=G.series_cont.prodMk G.field_ct

theorem field_bound (z:Probe):‖G.X z‖≤slope (δ C q)*cost z.2.2:=by
  refine le_of_tendsto' (G.reads z).tracks.size fun i=>?_
  exact ((G.cmp i).le G.small _).trans
    (mul_le_mul_of_nonneg_left (sample_size ..) (slope_pos G.small).le)

def cap (v:Spatial):=max (cost v) (slope (δ C q)*cost v)
theorem estimate (z:Probe):‖G.trajectory z‖≤cap (C:=C) (q:=q) z.2.2:=
  max_le_max (G.series_norm _) (G.field_bound _)

end Family
end Cell
end UV.PhotonLimit
