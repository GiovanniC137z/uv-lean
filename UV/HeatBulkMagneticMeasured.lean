import UV.HeatBulkMagneticAmplitude
import UV.HeatBulkMagneticProduct
import UV.HeatBulkMagneticBladeWeight

/-! Pointwise Fourier transform of the magnetic observable in the original real phase convention, with explicit orthogonality and the exact carrier factor. -/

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

variable (u:Window ℝ) (g:Window S)
def detector (u:Window ℝ) (g:Window S):Tests:=curl (tensor u g).pulse
theorem curl_amp (f:Scalar) (r:ℝ):
    amplitude (curl f) p r=
    listen p r (Fourier.d 2 f) • axis 1 - listen p r (Fourier.d 1 f) • axis 2:=by
  have e:listen p r 0=0:=by simp [listen]
  have h:listen p r (-Fourier.d 1 f)= -listen p r (Fourier.d 1 f):=by
    simp only [listen,SchwartzMap.neg_apply,mul_neg,integral_neg]
  rw [Fourier.amplitude,Fin.sum_univ_four]
  change listen p r 0 • axis 0+listen p r (Fourier.d 2 f) • axis 1+
    listen p r (-Fourier.d 1 f) • axis 2+listen p r 0 • axis 3=_
  rw [e,h,zero_smul,zero_add,zero_smul,add_zero,neg_smul,sub_eq_add_neg]

theorem cosine_read:amplitude (detector u g) p 0=0:=by
  simp only [detector,curl_amp,(derivative p (tensor u g) _).1,zero_smul,sub_zero]
theorem sine_read:amplitude (detector u g) (join q k) (π/2)=u.val q • g.vector k:=by
  rw [detector,curl_amp,(derivative _ _ _).2,(derivative _ _ _).2,tensor_read,
    show join q k 2=k 1 from spatial q k 1,show join q k 1=k 0 from spatial q k 0,
    Window.vector,blade,smul_sub,smul_sub,smul_smul,smul_smul,smul_smul,smul_smul]
  congr 2 <;> ring

end Magnetic
end Volume
end UV.HeatBulk
