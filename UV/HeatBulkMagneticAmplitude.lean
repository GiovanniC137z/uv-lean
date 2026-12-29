import UV.HeatBulkMagneticRealWave
import UV.HeatBulkMagneticCurl

/-! The cosine transform of the potential is the chosen window. Its sine transform vanishes. Taking the curl differentiates the original real position-space test. -/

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

theorem cosine (f:Window V):listen p 0 f.pulse=f.val p:=by
  have h:=integral_re (wave_int f p)
  rw [wave_value] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards with x
  change _=(waveAt f p x).re
  rw [waveAt,←Window.pulse_read,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,Complex.exp_ofReal_mul_I_re,Real.cos_neg,tone,add_zero]

theorem sine (f:Window V):listen p (π/2) f.pulse=0:=by
  have h:=integral_im (wave_int f p)
  rw [wave_value] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards with x
  change _=(waveAt f p x).im
  rw [waveAt,←Window.pulse_read,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    zero_add,Complex.exp_ofReal_mul_I_im,Real.sin_neg,tone,Real.cos_add_pi_div_two]

theorem phase (f:Window V):listen p (π/2+π/2) f.pulse= -f.val p:=by
  rw [←cosine p f,listen,listen,←integral_neg]
  exact integral_congr_ae (ae_of_all _ fun _=>by simp only [tone,←add_assoc,Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two,neg_mul,add_zero])
theorem derivative (f:Window V) (i:Fin 4):
    listen p 0 (Fourier.d i f.pulse)=0 ∧ listen p (π/2) (Fourier.d i f.pulse)=p i*f.val p:=by
  rw [Fourier.first,Fourier.first,zero_add,sine,phase]
  simp

end Magnetic
end Volume
end UV.HeatBulk
