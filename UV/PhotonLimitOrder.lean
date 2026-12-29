import UV.PhotonLimitSlabReading

/-! Both weak limits hold against every bounded continuous function of a tempered field with the topology of pointwise convergence on Schwartz tests. -/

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
variable {P:Parameters} {C q:ℝ} {G:Family P C q}

set_option synthInstance.maxHeartbeats 120000
open Tempered Testing

namespace Process
variable (V:G.Process)


theorem time (n:ℕ):
    State.Weak (fun j=>(V.finite n j).state) (V.box n).state:=
  State.order_limit (V.box n).reads (fun j=>(V.finite n j).reads)
    (fun j=>(V.finite n j).control) (V.box n).control (fun f=>(G.first_tracks n f).char)
theorem space:
    State.Weak (fun n=>(V.box n).state) V.bulk.state:=
  State.order_limit V.bulk.reads (fun n=>(V.box n).reads) (fun n=>(V.box n).control)
    V.bulk.control (fun f=>(G.second_tracks f).char)

theorem ordered:
    (∀ n,Tendsto (G.D n).T atTop atTop ∧
      State.Weak (fun j=>(V.finite n j).state) (V.box n).state) ∧
    Tendsto (fun n=>(G.S n).R) atTop atTop ∧
    State.Weak (fun n=>(V.box n).state) V.bulk.state:=
  ⟨fun n=>⟨(G.D n).large,V.time n⟩,G.large,V.space⟩

theorem finite_normalization (n j:ℕ) (f:Tests):
    (V.finite n j).state.char f=(G.S n).raw ((G.D n).T j) (packed (G.S n) f)/
      ((G.S n).Z ((G.D n).T j):ℂ):=by
  rw [(V.finite n j).reads.char]
  exact (G.S n).normalize _ _

theorem stationary (f:Tests) (h:Event):
    V.bulk.state.char (translate h f)=V.bulk.state.char f:=by
  rw [V.bulk.reads.char,V.bulk.reads.char]
  exact G.invariant f h
end Process

end Family
end Cell
end UV.PhotonLimit
