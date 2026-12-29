import UV.PhotonLimitFutureSpace
import UV.PhotonLimitPairKernel

/-! The magnetic reading is the distributional curl of the limiting transverse potential. Both halves are evaluated on a common sample. -/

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


def past:=V.bulk.state.pull reflectedCurl
def future:=V.bulk.state.pull futureCurl

theorem on_characters:V.past.PositivePair V.future:=by
  intro I h f
  unfold past future
  simp_rw [V.bulk.reads.kernel]
  exact G.reflection (fun i=>(f i).val) (fun i=>(f i).property)

theorem magnetic_positive:V.past.PositiveHistories V.future:=V.on_characters.all

end Process

end Family
end Cell
end UV.PhotonLimit
