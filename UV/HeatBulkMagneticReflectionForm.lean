import UV.HeatBulkMagneticSuperposition
import UV.HeatBulkMagneticLagReading

/-! The reflection form of one smooth measurement is a finite sum of field covariances. Every term uses the same random tempered distribution. -/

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
variable {I:Type} [Fintype I] (t w:I→ℝ) (n:ℕ)

variable {D:Law} (Y:State D Tests)
def form {D:Law} (Y:State D Tests) (F:Scalar):=
  ∫ x,Y.z x (reflectedTest (curl F))*Y.z x (curl F) ∂D.μ
theorem form_identity (h:M.Describes Y K):
    form Y (combination g t w n)=
    ∑ i,∑ j,w i*w j*Annulus.reading g Y n (t i) (t j):=by
  let L:=fun i=>field g n (-t i)
  let R:=fun j=>field g n (t j)
  let P:=fun i j (x:D.Ω)=>w i*w j*(Y.z x (L i)*Y.z x (R j))
  have m (i j:I):Integrable (P i j) D.μ:=(h.covariance (L i) (R j)).1.const_mul _
  have p:(fun x=>Y.z x (reflectedTest (curl (combination g t w n)))*
      Y.z x (curl (combination g t w n)))=fun x=>∑ i,∑ j,P i j x:=by
    funext x
    rw [mirror_combination,curl_combination]
    simp only [map_sum,map_smul,smul_eq_mul,Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
    simp only [P,L,R]
    ring
  rw [form,p,integral_finset_sum _ fun i _=>integrable_finset_sum _ fun j _=>m i j]
  simp_rw [fun i=>integral_finset_sum Finset.univ (fun j _=>m i j)]
  simp only [P,L,R,integral_const_mul,Annulus.reading]
end TimeTest

end Magnetic
end Volume
end UV.HeatBulk
