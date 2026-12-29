import UV.HeatBulkConverges
import UV.HeatBulkPackedSlide
import UV.HeatBulkRotationPhi

/-! The tilted law, and hence the limit law, is invariant under all spacetime translations. The limit is tested by all bounded weakly continuous observations. -/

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

theorem box_weyl (M:Model) (B:Box) (h:V) (F:Tests):
    (M.law B).weyl (M.realField B (shiftTests h F))=(M.law B).weyl (M.realField B F):=
  (Action.slide B.R h).weyl B.pos B.big M.ha M.e (Action.slides B.pos B.big M.ha M.e h)
    (Fourier.packed B F) (Fourier.packed B (shiftTests h F)) (packed_slide B F h)

theorem stationary_char (h:V) (F:Tests):
    G.bulk.state.char (shiftTests h F)=G.bulk.state.char F:=by
  rw [G.bulk.reads.char,G.bulk.reads.char]
  exact tendsto_nhds_unique ((G.test (shiftTests h F)).tracks.char.congr
    fun n=>box_weyl M (t n) h F) (G.test F).tracks.char

theorem stationary (h:V) (g:Observation Tests):
    (G.bulk.state.pull (shiftTests h)).observe g=G.bulk.state.observe g:=
  G.bulk.control.invariant _ (G.stationary_char h) g

end Model.Run
end Volume
end UV.HeatBulk
