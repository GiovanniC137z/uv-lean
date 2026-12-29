import UV.HeatBulkMagneticMirror

/-! A positive translate with smaller support radius leaves an open gap next to the reflection plane. The curl therefore vanishes there too. -/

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
namespace TimeTest
open PhotonLimit.Tempered
open Metric
open scoped SchwartzMap
variable (f:SchwartzMap ℝ ℝ) (w:SchwartzMap S ℝ)

def Future (F:Scalar):Prop:=∃ d:ℝ,0<d ∧ ∀ x:V,x 0<d→F x=0

theorem future {n:ℕ} {t:ℝ} (p:Spectral.gap n<t):
    Future (probeAt (pulse n) g t):=by
  refine ⟨t-Spectral.gap n,sub_pos.mpr p,fun x h=>?_⟩
  obtain ⟨⟨s,y⟩,rfl⟩:=split.symm.surjective x
  change join s y 0<_ at h
  rw [carrier] at h
  change probeAt _ _ _ (join s y)=_
  have z:pulse n (s-t)=0:=by
    by_contra e
    linarith only [(abs_lt.mp (pulse_small e)).1,h]
  rw [probe_read,z,zero_mul]

theorem Future.curl_zero {F:Scalar} (h:Future F):
    ∃ d:ℝ,0<d ∧ ∀ x:V,x 0<d→∀ i,curl F i x=0:=by
  obtain ⟨d,p,u⟩:=h
  refine ⟨d,p,fun x a i=>?_⟩
  have z:⇑F=ᶠ[𝓝 x] (fun _=>0):=by
    have m:Continuous (fun y:V=>y 0):=(EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 4) 0).continuous
    exact ((m.tendsto x).eventually (gt_mem_nhds a)).mono fun y b=>u y b
  have b:fderiv ℝ F x=0:=by rw [z.fderiv_eq, fderiv_const_apply]
  fin_cases i
  · rfl
  · exact (curl_read F x).1.trans (by rw [b];rfl)
  · exact (curl_read F x).2.trans (by rw [b];simp)
  · rfl
end TimeTest

end Magnetic
end Volume
end UV.HeatBulk
