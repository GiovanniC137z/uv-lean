import UV.HeatBulkFourierVector
import UV.PhotonLimitRecover

/-! All Schwartz probes converge jointly along the same increasing subsequence. Their limit is centered and kills every gradient. -/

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

def field (F:Tests):G.P.H:=∑ i,∫ x,restore (F i) x • G.X x (osAxis i).val
theorem test (F:Tests):
    G.chart.Match (fun n=>M.A (t n) (Fourier.packed (t n) F)) (G.field F):=by
  simp only [Fourier.packed,map_sum,field]
  exact Chart.Match.sum Finset.univ
    (fun n i=>M.A (t n) (sensor (t n) (restore (F i)) (osAxis i).val))
    (fun i=>∫ x,restore (F i) x • G.X x (osAxis i).val)
    (fun i=>G.matched (restore (F i)) (osAxis i).val)

theorem null_grad (f:Scalar):G.field (grad f)=0:=by
  apply (G.test _).unique
  simp only [packed_grad,map_zero]
  simpa only [map_zero] using G.chart.basic 0

theorem centered (F:Tests):G.P.mean (G.field F)=0:=
  tendsto_nhds_unique (G.test F).tracks.avg
    (tendsto_const_nhds.congr fun n=>((M.cmp (t n)) (Fourier.packed (t n) F)).1.symm)

theorem covariance (F H:Tests):
    Tendsto (fun n=>⟪M.A (t n) (Fourier.packed (t n) F),M.A (t n) (Fourier.packed (t n) H)⟫) atTop
      (𝓝 ⟪G.field F,G.field H⟫):=
  (G.test F).pair (G.test H)

end Model.Run
end Volume
end UV.HeatBulk
