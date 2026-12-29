import UV.HeatBulkRealization

/-! Weak convergence is tested on the entire weak dual, with no exceptional subsequence depending on the observation. -/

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
open Detector PhotonLimit
open scoped Classical
namespace Model.Run
variable {M:Model} {t:ℕ→Box} (G:M.Run t)
open scoped BoundedContinuousFunction
open BoundedContinuousFunction
open Fourier Testing
set_option synthInstance.maxHeartbeats 150000

def boxState (M:Model) (B:Box):M.Realizes (M.law B) (M.realField B):=
  (M.realizable B).some
def bulk:M.Realizes G.P G.field:=G.realizable.some

theorem converges:State.Weak (A:=M.law ∘ t) (fun n=>(boxState M (t n)).state) G.bulk.state:=
  State.order_limit G.bulk.reads (fun n=>(boxState M (t n)).reads)
    (fun n=>(boxState M (t n)).control) G.bulk.control (fun F=>(G.test F).tracks.char)

end Model.Run
end Volume
end UV.HeatBulk
