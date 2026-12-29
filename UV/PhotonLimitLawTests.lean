import UV.PhotonLimitSmear

/-! Joint stationarity and reflection positivity for the limiting characteristic functional. Magnetic Weyl matrices admit arbitrary complex coefficients. -/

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


theorem tested (f:Tests) (τ:View):
    Tendsto (fun n=>(G.D n).char (G.wire f τ n)) atTop (𝓝 (G.law.weyl (G.potential f τ))):=
  (G.wire_match f τ).tracks.char

theorem stationary (f:Tests) (h:Event):
    G.law.weyl (G.potential f (move h))=G.law.weyl (G.potential f plain):=
  tendsto_nhds_unique (G.tested f (move h)) ((G.tested f plain).congr
    fun n=>((G.D n).moved_char h (G.wire_moved f n h)).symm)

variable {I:Type} [Fintype I]
theorem reflected (f:I→Tests) (p:∀ i,Future (f i)):
    Good (fun i j=>G.law.weyl (G.potential (f i) turn-G.potential (f j) plain)):=by
  refine Good.limit (l:=atTop) (K:=fun n i j=>
    (G.D n).char (G.wire (f i) turn n-G.wire (f j) plain n)) ?_ ?_
  · exact fun n=>(G.D n).reflected_char _ _ fun i=>G.wire_reflected _ n (p i)
  intro i j
  simp only [TimeLimit.char,map_sub]
  exact ((G.wire_match _ _).sub (G.wire_match _ _)).tracks.char

theorem magnetic_positive (f:I→Tests) (p:∀ i,Future (f i)):
    Good (fun i j=>G.law.weyl (G.magnetic (f i) turn-G.magnetic (f j) plain)):=
  G.reflected (fun i=>curl (f i)) fun i=>(p i).curl

end Family
end Cell
end UV.PhotonLimit
