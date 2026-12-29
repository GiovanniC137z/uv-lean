import UV.PhotonLimitInvariantState
import UV.PhotonLimitMagneticHistory

/-! Spacetime stationarity of the same bulk distribution on all bounded weakly continuous observations. -/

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


def shiftTests (h:Event):Tests→L[ℝ] Tests:=ContinuousLinearMap.pi fun i=>
  (Tempered.shift h).comp (ContinuousLinearMap.proj i)

theorem stationary_law (h:Event) (g:Observation Tests):
    (V.bulk.state.pull (shiftTests h)).observe g=V.bulk.state.observe g:=
  V.bulk.control.invariant (shiftTests h) (fun f=>V.stationary f h) g
end Process

end Family
end Cell
end UV.PhotonLimit
