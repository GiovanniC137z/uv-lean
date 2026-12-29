import UV.HeatBulkLimitLaw
import UV.HeatBulkAgreeGradient

/-! Every subsequential limit is stationary, centered and transverse, with the two-sided Maxwell bounds and soft suppression for the same spectral density. -/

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
namespace Model
variable (M:Model) (B:Box)
open Fourier Testing
set_option synthInstance.maxHeartbeats 150000
variable {D:Law} (Y:State D Tests) (t:ℕ→Box)

structure Describes (M:Model) {D:Law} (Y:State D Tests) (K:V→V→V→ℝ):Prop where
  transverse:∀ᵐ s ∂D.μ,∀ f,Y.z s (grad f)=0
  stationary:∀ h g,(Y.pull (shiftTests h)).observe g=Y.observe g
  centered:∀ F,Integrable (fun s=>Y.z s F) D.μ ∧ (∫ s,Y.z s F ∂D.μ)=0
  matrix:M.Spectrum K
  covariance:∀ F H,Integrable (fun s=>Y.z s F*Y.z s H) D.μ ∧
    Integrable (spectral K F H) ∧
    (∫ s,Y.z s F*Y.z s H ∂D.μ)=∫ p,spectral K F H p

theorem describe (l:M.limitLaw Y):∃ K,M.Describes Y K:=by
  obtain ⟨u,G,h⟩:=M.identify Y l
  obtain ⟨W⟩:=G.density_exists
  refine ⟨W.K,Agreement.annihilates G h,?_,?_,W.spectrum,?_⟩
  · intro d g
    exact (h.pull _ g).trans ((G.stationary d g).trans (h g).symm)
  · intro F
    obtain ⟨a,b⟩:=Agreement.mean h G.bulk.reads F
    exact ⟨a,b.trans (G.centered F)⟩
  intro F H
  obtain ⟨a,b⟩:=Agreement.covariance h G.bulk.reads F H
  exact ⟨a,W.spectral_int F H,b.trans (W.represents F H)⟩

end Model
end Volume
end UV.HeatBulk
