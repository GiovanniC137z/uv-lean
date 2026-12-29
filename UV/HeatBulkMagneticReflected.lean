import UV.HeatBulkMagneticPhase

/-! Exact curl amplitudes and the reflected covariance integrand. Reflection changes the sign of the temporal center, so the cosine depends on the sum of the centers. -/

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

variable (n:ℕ) (s t r:ℝ)
def field:=curl (probeAt (pulse n) g t)
theorem read:
    amplitude (field g n t) (join q k) r=(mode n q*sin (q*t+r)) • g.vector k:=by
  rw [field,curl_amp,Fourier.first,Fourier.first,probe_phase,←add_assoc,Real.cos_add_pi_div_two,
    show join q k 2=k 1 from spatial q k 1,show join q k 1=k 0 from spatial q k 0,
    Window.vector,blade,smul_sub,smul_sub,smul_smul,smul_smul,smul_smul,smul_smul]
  congr 2 <;> ring

theorem scales {T:V→V→ℝ} (l:Model.Bilinear T) (v:V) (s t:ℝ):
    T (s • v) (t • v)=s*t*T v v:=by
  have z (w:V):T 0 w=0 ∧ T w 0=0:=by
    have p:=l 1 0 0 w
    simp only [smul_zero,zero_add,one_mul] at p
    constructor <;> linarith only [p.1,p.2]
  have h:=(l s v 0 (t • v)).1
  have a:=(l t v 0 v).2
  simp only [add_zero,(z _).1,(z _).2] at h a
  rw [h,a,mul_assoc]

include H in
theorem reflected:
    Model.spectral K (field g n (-s)) (field g n t) (join q k)=
      timeFactor*mode n q^2*cos (q*(s+t))*kernel K g q k:=by
  simp only [Model.spectral,read,add_zero,Real.sin_add_pi_div_two,mul_neg,Real.sin_neg,
    Real.cos_neg,scales (H.linear _),kernel,product_factor,mul_add q s t,Real.cos_add]
  ring
end TimeTest

end Magnetic
end Volume
end UV.HeatBulk
