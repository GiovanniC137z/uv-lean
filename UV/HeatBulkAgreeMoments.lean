import UV.HeatBulkAgreement

/-! The canonical and arbitrary weak limits agree on first and mixed second moments. Both integrability and the values of the moments transfer through the joint marginal. -/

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
open scoped BoundedContinuousFunction
namespace Agreement
variable {D P:Law} {Y:State D Tests} {Z:State P Tests}
set_option synthInstance.maxHeartbeats 150000

variable (h:Same Y Z)
include h
theorem integrals (F H:Tests) (f:ℝ×ℝ→ℝ) (m:Measurable f)
    (a:Integrable (f ∘ two Z F H) P.μ):
    Integrable (f ∘ two Y F H) D.μ ∧ (∫ s,f (two Y F H s) ∂D.μ)=∫ s,f (two Z F H s) ∂P.μ:=by
  have r:AEMeasurable (two Y F H) D.μ:=(two_m (Y:=Y) F H).aemeasurable
  have q:AEMeasurable (two Z F H) P.μ:=(two_m (Y:=Z) F H).aemeasurable
  constructor
  · rw [←integrable_map_measure m.aestronglyMeasurable r,h.map F H,
      integrable_map_measure m.aestronglyMeasurable q]
    exact a
  rw [←integral_map r m.aestronglyMeasurable,h.map F H,integral_map q m.aestronglyMeasurable]

variable {X:Tests→P.H} (a:Z.Reads X)
include a
theorem mean (F:Tests):
    Integrable (fun s=>Y.z s F) D.μ ∧ (∫ s,Y.z s F ∂D.μ)=P.mean (X F):=by
  obtain ⟨b,c⟩:=integrals h F F Prod.fst measurable_fst ((P.first _).congr (a F).symm)
  exact ⟨b,c.trans (integral_congr_ae (a F))⟩
theorem covariance (F H:Tests):
    Integrable (fun s=>Y.z s F*Y.z s H) D.μ ∧ (∫ s,Y.z s F*Y.z s H ∂D.μ)=⟪X F,X H⟫:=by
  let f:ℝ×ℝ→ℝ:=fun z=>z.1*z.2
  have e:(f ∘ two Z F H)=ᵐ[P.μ] (⇑(X F)*⇑(X H)):=(a F).mul (a H)
  obtain ⟨b,c⟩:=integrals h F H f (measurable_fst.mul measurable_snd)
    (((Lp.memLp (X F)).integrable_mul (Lp.memLp (X H))).congr e.symm)
  rw [P.pair]
  exact ⟨b,c.trans (integral_congr_ae e)⟩

end Agreement
end Volume
end UV.HeatBulk
