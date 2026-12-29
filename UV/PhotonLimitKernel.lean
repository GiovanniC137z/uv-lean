import UV.PhotonLimitEchoPositive
import UV.PhotonLimitNearSite

/-! Taking the time limit first leaves a genuine continuum of times for the subsequent spatial multiplier, on the common full-measure set. -/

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

def kernel (u v w:Spatial) (t:ℝ):=limUnder atTop (W.table u v w t)

theorem approach (b:W.GoodPoint u) (v w:Spatial):
    Continuous (W.kernel u v w) ∧
      ∀ t,Tendsto (W.table u v w t) atTop (𝓝 (W.kernel u v w t)):=by
  obtain ⟨g,l,z⟩:=dense_time (fun n t=>W.table u v w t n) _
    (W.regular (v:=v) (w:=w) b) (W.table_rat b v w)
  have e:W.kernel u v w=g:=funext fun t=>(z t).limUnder_eq
  rw [e]
  exact ⟨l,z⟩

theorem table_size (n:ℕ) (u v w:Spatial) (t:ℝ):
    |W.table u v w t n|≤slope (δ C q)*‖v‖*(slope (δ C q)*‖w‖):=
  (W.B n).within fun i _=>G.tab_bound i v w t u

theorem size (b:W.GoodPoint u) (v w:Spatial) (t:ℝ):
    |W.kernel u v w t|≤slope (δ C q)*‖v‖*(slope (δ C q)*‖w‖):=
  le_of_tendsto' (((W.approach b v w).2 t).abs) (fun n=>W.table_size n u v w t)

theorem even (b:W.GoodPoint u) (v:Spatial) (t:ℝ):
    W.kernel u v v (-t)=W.kernel u v v t:=by
  have z:=(W.approach b v v).2
  apply tendsto_nhds_unique (z (-t))
  refine (z t).congr (fun n=>?_ )
  simp only [table,Blend.scalar]
  refine Finset.sum_congr rfl fun i _=>?_
  unfold tab Mesh.lift Mesh.blank
  split
  · dsimp only
    rw [(G.D _).stationary.symmetry]
  rfl

end Average

end Family
end Cell
end UV.PhotonLimit
