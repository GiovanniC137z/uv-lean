import UV.HeatBulkMagneticInverse

/-! The complex inverse corresponds pointwise to a real Schwartz test. The two real phases give its cosine and negative-sine Fourier amplitudes. -/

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
open UV.RootMagneticPhysicalFourier
namespace Window
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] (f:Window E)
open scoped SchwartzMap

def pulse:SchwartzMap E ℝ:=
  SchwartzMap.bilinLeftCLM ((ContinuousLinearMap.mul ℝ ℝ).comp Complex.reCLM)
    (Function.HasTemperateGrowth.const (1:ℝ)) f.wave

theorem pulse_read (x:E):(f.pulse x:ℂ)=f.wave x:=by
  change (((f.wave x).re*1:ℝ):ℂ)=_
  rw [mul_one,Complex.conj_eq_iff_re.mp (f.reality x)]

theorem term_int (x:E):Integrable (f.term x):=by
  apply f.cycles.integrable.norm.mono'
  · exact ((show Continuous (fun y=>Complex.exp ((2*π*⟪y,x⟫:ℝ)*Complex.I)) by
      fun_prop).mul f.cycles.continuous).aestronglyMeasurable
  filter_upwards with y
  rw [term,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

end Window
open UV.RootMagneticPhysicalFourier
def waveAt (f:Window V) (p x:V):ℂ:=Complex.exp ((-⟪p,x⟫:ℝ)*Complex.I)*f.wave x
theorem wave_int (f:Window V) (p:V):Integrable (waveAt f p):=by
  apply f.wave.integrable.norm.mono'
  · exact ((show Continuous (fun x=>Complex.exp ((-⟪p,x⟫:ℝ)*Complex.I)) by
      fun_prop).mul f.wave.continuous).aestronglyMeasurable
  filter_upwards with x
  rw [waveAt,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
theorem wave_value (f:Window V) (p:V):(∫ x,waveAt f p x)=(f.val p:ℂ):=by
  rw [←f.forward p,physicalFourierIntegral]
  exact integral_congr_ae (ae_of_all _ fun x=>by rw [waveAt,real_inner_comm,Complex.ofReal_neg])

end Magnetic
end Volume
end UV.HeatBulk
