import UV.PhotonLimitAxes
import UV.PhotonLimitDenseTime

/-! Away from the origin every sufficiently fine grid supplies one legitimate nonzero site, common to all times, observables, and polarizations. -/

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
open Parameters Mesh ConvexLimit
namespace Family
variable {P:Parameters} {C q:ℝ} {G:Family P C q}
namespace Average
variable (W:G.Average) {u:Spatial}

theorem near (G:Family P C q) (a:u≠0):
    ∀ᶠ n in atTop,∃ k:Mode,snap (G.S n).R u=p (G.S n).R k ∧
      (∀ v w t,G.tab n v w t u=(G.S n).echo (G.D n).A k v w t) ∧
      freq (G.S n).R k≤‖u‖+1:=by
  have z:=(snap_limit u).comp G.large
  filter_upwards [z.eventually (isOpen_ne.mem_nhds a),
    z.norm.eventually (gt_mem_nhds (lt_add_one ‖u‖))] with n h b
  let i:=key (G.S n).R u
  have x:i≠0:=fun t=>h ((congrArg (mark (G.S n).R) t).trans (mark_zero _))
  have y:snap (G.S n).R u=p (G.S n).R ⟨i,x⟩:=mark_eq ..
  refine ⟨_,y,fun v w t=>blank_mode (fun k=>(G.S n).echo (G.D n).A k v w t) ⟨i,x⟩,?_⟩
  rw [freq,←y]
  exact b.le

theorem regular {v w:Spatial} (b:W.GoodPoint u) (t s:ℝ):
    ∀ᶠ n in atTop,dist (W.table u v w t n) (W.table u v w s n)≤
      (slope (δ C q)*(√2*‖v‖)*(slope (δ C q)*‖w‖)*√(‖u‖+1))*√|t-s|:=by
  simp only [Real.dist_eq,table,←Blend.diff]
  apply Blend.bounded W.late
  filter_upwards [near G b.1] with i r
  obtain ⟨k,_,h,p⟩:=r
  rw [h,h]
  exact (G.D i).modulated (G.cmp i) G.small p v w t s

end Average

end Family
end Cell
end UV.PhotonLimit
