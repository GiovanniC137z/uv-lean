import UV.HeatBulkMagneticReflectionForm

/-! The finite negative reflection matrix survives smooth time smearing. At sufficiently narrow width, the real test is strictly on one side of the plane. -/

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
open UV.MagneticObstruction
variable {ρ:Measure ℝ}
open TimeTest
variable {D:Law} (Y:State D Tests) (n:ℕ) (s t:ℝ)

variable {I:Type} [Fintype I] (τ w:I→ℝ)

theorem form_limit (h:M.Describes Y K):
    Tendsto (fun n=>TimeTest.form Y (combination A.g τ w n)) atTop
      (𝓝 (Spectral.quad (A.lag K) τ w 0)):=by
  simp only [form_identity _ _ _ _ _ h,Spectral.quad,add_zero]
  exact tendsto_finset_sum _ fun i _=>tendsto_finset_sum _ fun j _=>
    (A.reading_limit Y (τ i) (τ j) h).const_mul (w i*w j)

theorem separated (n:ℕ):∃ f:SchwartzMap ℝ ℝ,
    ∀ t x,combination A.g τ w n (join t x)=f t*A.g.pulse x:=by
  refine ⟨∑ i,w i • PhotonLimit.Tempered.shift (τ i) (pulse n),fun t x=>?_⟩
  have r (i:I):PhotonLimit.Tempered.shift (τ i) (pulse n) t=pulse n (t-τ i):=by
    change pulse n (-(τ i)+t)=_
    rw [sub_eq_neg_add]
  have z {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L:I→SchwartzMap E ℝ) (x:E):
      (∑ i,L i) x=∑ i,L i x:=
    map_sum (⟨⟨fun f:SchwartzMap E ℝ=>f x,rfl⟩,fun _ _=>rfl⟩:SchwartzMap E ℝ→+ℝ) L Finset.univ
  simp only [combination,z,SchwartzMap.smul_apply,smul_eq_mul,r,
    probe_read,Finset.sum_mul,mul_assoc]

theorem negative (h:M.Describes Y K):
    ∃ F:Scalar,(∃ f:SchwartzMap ℝ ℝ,∀ t x,F (join t x)=f t*A.g.pulse x) ∧
      Future F ∧ (∃ d:ℝ,0<d ∧ ∀ x:V,x 0<d→∀ i,curl F i x=0) ∧
      Integrable (fun x=>Y.z x (reflectedTest (curl F))*Y.z x (curl F)) D.μ ∧
      TimeTest.form Y F<0:=by
  obtain ⟨J,i,σ,v,p,l⟩:=A.witness h
  obtain ⟨n,e,b⟩:=((combination_future A.g σ v p).and
    ((A.form_limit Y σ v h).eventually (gt_mem_nhds l))).exists
  exact ⟨_,A.separated σ v n,e,e.curl_zero,(h.covariance _ _).1,b⟩
end Annulus

end Magnetic
end Volume
end UV.HeatBulk
