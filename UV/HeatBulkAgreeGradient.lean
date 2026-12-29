import UV.HeatBulkJetLimit
import UV.HeatBulkAgreeMoments

/-! Every weakly equivalent realization annihilates every gradient on a single full-probability event, with no samplewise seminorm bound postulated for the new realization. -/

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

theorem simultaneous (l:∀ f,∀ᵐ s ∂D.μ,Y.z s (grad f)=0):
    ∀ᵐ s ∂D.μ,∀ f,Y.z s (grad f)=0:=by
  letI:=record_countable
  obtain ⟨q,b⟩:=sequence_in_range note
  filter_upwards [ae_all_iff.mpr (fun i=>l (q i))] with s d
  intro f
  obtain ⟨n,r⟩:=b f
  have c:Continuous grad:=continuous_pi fun i=>(Fourier.d i).continuous
  have a:=((Y.z s:Tests→L[ℝ] ℝ).continuous.comp c).tendsto f
  exact tendsto_nhds_unique (a.comp (recover (u:=q ∘ n) r))
    (tendsto_const_nhds.congr fun i=>(d (n i)).symm)

theorem annihilates {M:Model} {t:ℕ→Box} (G:M.Run t) (h:Same Y G.bulk.state):
    ∀ᵐ s ∂D.μ,∀ f,Y.z s (grad f)=0:=by
  refine simultaneous fun f=>?_
  obtain ⟨b,e⟩:=covariance h G.bulk.reads (grad f) (grad f)
  rw [G.null_grad,inner_zero_left] at e
  have a:=(integral_eq_zero_iff_of_nonneg (fun s=>mul_self_nonneg (Y.z s (grad f))) b).mp e
  filter_upwards [a] with s hs
  exact mul_self_eq_zero.mp hs

end Agreement
end Volume
end UV.HeatBulk
