import UV.HeatBulkMagneticUpper
import UV.HeatBulkMagneticTail

/-! Both envelopes hold simultaneously for almost every positive squared frequency, with no evaluation on exceptional slices. -/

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
open Fourier Testing
namespace Magnetic
open scoped FourierTransform
set_option synthInstance.maxHeartbeats 160000
variable (q:ℝ) (k:S) (p:V)
variable {M:Model} {K:V→V→V→ℝ} (H:M.Spectrum K)
variable (u:Window ℝ) (g:Window S)
namespace Annulus
variable (A:Annulus M)

def Control (f:ℝ→ℝ):Prop:=
  ∀ᵐ x:ℝ ∂volume,0<x →
    |x^2*f x-x+A.moment|≤A.error x ∧
    (x<A.b→f x≤A.cap x ∧ A.cap x <1/(x+A.moment))

include H in
theorem interval:A.Control (frequency K A.g):=by
  filter_upwards [regular_squared H] with x l
  intro p
  have e:=(sq_sqrt p.le)
  have r:0<(√x)^2:=e.symm ▸ p
  constructor
  · simpa only [frequency,e] using A.high H r (l p)
  intro b
  have y:(√x)^2<A.b:=e.trans_lt b
  exact ⟨by simpa only [frequency,e] using A.soft H r y (l p),A.gap p⟩
end Annulus

end Magnetic
end Volume
end UV.HeatBulk
