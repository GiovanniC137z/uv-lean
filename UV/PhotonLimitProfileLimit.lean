import UV.PhotonLimitProfiles

/-! The averaged density has its own dominated limit, including the discrepancy between the true lattice factor and its continuous value. -/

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

theorem term_limit (a:W.GoodPoint u) (v x:Spatial) (t:ℝ):
    Tendsto (fun n=>W.integrand v x t n u) atTop
      (𝓝 (Mesh.amplitude x u*W.kernel u v v t)):=by
  let f (i:ℕ):=G.tab i v v t u
  let h (i:ℕ):=Mesh.amplitude x (snap (G.S i).R u)
  let r:=Mesh.amplitude x u
  have b:Tendsto h atTop (𝓝 r):=by
    have g:=(amplitude_ct a.1 x).tendsto.comp ((snap_limit u).comp G.large)
    exact g
  have e:Tendsto (fun i=>|(h i-r)*f i|) atTop (𝓝 0):=by
    have y:=((b.sub_const r).abs.mul_const (sizeBound C q v))
    rw [sub_self,abs_zero,zero_mul] at y
    refine squeeze_zero (fun _=>abs_nonneg _) (fun i=>?_) y
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (G.tab_bound ..) (abs_nonneg _)
  have d:Tendsto (fun i=>(h i-r)*f i) atTop (𝓝 0):=by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [dist_zero_right,Real.norm_eq_abs] using e
  have g:=(avg_limit W.late W.B d).add (((W.approach a v v).2 t).const_mul r)
  rw [zero_add] at g
  refine g.congr fun n=>?_
  change (W.B n).avg (fun i=>(h i-r)*f i)+r*(W.B n).avg f=
    (W.B n).avg (fun i=>h i*f i)
  simp only [sub_mul,Blend.diff,Blend.lin,sub_add_cancel]

theorem integrated (v x:Spatial) (t:ℝ):
    Tendsto (fun n=>∫ u,W.integrand v x t n u) atTop
      (𝓝 (∫ u,Mesh.amplitude x u*W.kernel u v v t)):=by
  apply tendsto_integral_of_dominated_convergence (fun u=>wall u*sizeBound C q v)
    (fun n=>(W.weighted_int v x t n).aestronglyMeasurable) (wall_int.mul_const _)
    (fun n=>no_zero.mono fun _=>W.wave_bound v x t n)
  exact W.full.mono fun _ a=>W.term_limit a v x t

end Average

end Family
end Cell
end UV.PhotonLimit
