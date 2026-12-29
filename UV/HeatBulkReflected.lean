import UV.HeatBulkFourierVector

/-! The cosine amplitude of a real vector test is even, and its sine amplitude is odd. These identities determine the normalization of the paired frequency integral. -/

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

theorem amp_even:amplitude F (-p) 0=amplitude F p 0:=by
  ext i
  simp only [amp_read,listen,tone,inner_neg_left,add_zero,Real.cos_neg]

theorem amp_odd:amplitude F (-p) (π/2)= -amplitude F p (π/2):=by
  ext i
  simp only [PiLp.neg_apply,amp_read,listen,tone,inner_neg_left,Real.cos_add_pi_div_two,
    Real.sin_neg,neg_neg,neg_mul,integral_neg]

theorem forward_angle:angle (mate k)=if Action.forward k then π/2 else 0:=by
  change (if Action.forward (mate k) then _ else _)=_
  simp only [Action.parity,ite_not]

end Fourier
end Volume
end UV.HeatBulk
