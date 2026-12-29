import UV.HeatBulkMagneticTensor

/-! Pointwise spatial phase shift for the fixed real curl potential. No directional average is taken. -/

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

open UV.RootMagneticPhysicalFourier
theorem spatial_phase (r:ℝ):
    (∫ x,cos (⟪k,x⟫+r)*g.pulse x)=cos r*g.val k:=by
  let A:ℂ:=Complex.exp ((-r:ℝ)*Complex.I)
  let B:=fun x:S=>Complex.exp (-((⟪x,k⟫:ℝ):ℂ)*Complex.I)*g.wave x
  have l:Integrable B:=by
    refine g.wave.integrable.norm.mono' (by unfold B;fun_prop) ?_
    filter_upwards with t
    simp only [B,norm_mul,←Complex.ofReal_neg,Complex.norm_exp_ofReal_mul_I,one_mul,le_refl]
  have h:=integral_re (l.const_mul A)
  rw [integral_const_mul,show (∫ x,B x)=(g.val k:ℂ) from g.forward k] at h
  have z: (A*(g.val k:ℂ)).re=cos r*g.val k:=by
    simp only [A,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      sub_zero,Complex.exp_ofReal_mul_I_re,Real.cos_neg]
  refine Eq.trans (integral_congr_ae ?_) (h.trans z)
  filter_upwards with x
  change _=(A*B x).re
  simp only [A,B,←mul_assoc,←Complex.exp_add,←Window.pulse_read]
  have e:((-r:ℝ):ℂ)*Complex.I-↑⟪x,k⟫*Complex.I=((- (⟪k,x⟫+r):ℝ):ℂ)*Complex.I:=by
    rw [real_inner_comm x k]
    push_cast
    ring
  rw [neg_mul,←sub_eq_add_neg,e,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,Complex.exp_ofReal_mul_I_re,Real.cos_neg]
end TimeTest

end Magnetic
end Volume
end UV.HeatBulk
