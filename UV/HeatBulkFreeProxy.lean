import UV.HeatBulkFreeSum

/-! Projection onto transverse modes contracts the exact Fourier proxy. Each opposite pair of slots is counted once per lattice momentum. -/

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
open scoped Classical
namespace Fourier
open Detector Model.Run
variable (B:Box) (F:Tests) (k:MeanZeroMode) (p:V) (r:ℝ)
set_option synthInstance.maxHeartbeats 145000

theorem packed_proxy:‖packed B F‖^2≤proxy B F:=by
  let E:MeanZeroMode ≃ MeanZeroMode:=⟨mate,mate,Action.twin,Action.twin⟩
  have s:=sq_sum (packed_sum B F)
  have d:HasSum (fun k=>‖slotsAt B F (mate k)‖^2) (‖packed B F‖^2):=E.hasSum_iff.mpr s
  have b:=(((uniform_proxy B F).1.hasSum.mul_left (vol B.pos)⁻¹).mul_left 2)
  have w:‖packed B F‖^2+‖packed B F‖^2≤2*proxy B F:=by
    refine hasSum_le (fun i=>?_) (s.add d) b
    rw [←paired_free]
    exact add_le_add (le_bare B F i) (le_bare B F (mate i))
  linarith

end Fourier
end Volume
end UV.HeatBulk
