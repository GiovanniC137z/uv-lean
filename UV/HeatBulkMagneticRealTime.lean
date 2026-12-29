import UV.HeatBulkMagneticCosine

/-! Angular-frequency normalization for ordinary real-line Schwartz windows. Both transform directions are pointwise identities. -/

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

namespace Window
open UV.RootMagneticPhysicalFourier
def paired (u:Window ℝ):Window ℝ where
  val:=fun q=>u.val q^2
  smooth:=u.smooth.pow _
  compact:=u.compact.comp_left (g:=fun a=>a^2) (by simp)
  even:=fun q=>by rw [u.even]
def windowWeight (u:Window ℝ) (q:ℝ):=timeFactor*u.val q^2
theorem weight_integrable:Integrable u.windowWeight:=(test_int u).const_mul _
theorem weight_nonneg:0≤u.windowWeight q:=mul_nonneg time_pos.le (sq_nonneg _)

theorem cosine_forward:cosineLine u.pulse q=u.val q:=by
  let f:=fun t:ℝ=>Complex.exp (-((⟪t,q⟫:ℝ):ℂ)*Complex.I)*u.wave t
  have l:Integrable f:=by
    refine u.wave.integrable.norm.mono' (by unfold f;fun_prop) ?_
    filter_upwards with t
    simp only [f,norm_mul,←Complex.ofReal_neg,Complex.norm_exp_ofReal_mul_I,one_mul,le_refl]
  have h:=integral_re l
  rw [show (∫ t,f t)=(u.val q:ℂ) from u.forward q] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards with t
  change _=(f t).re
  simp only [f,carrier_inner,←pulse_read,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,←Complex.ofReal_neg,Complex.exp_ofReal_mul_I_re,Real.cos_neg]
  ring

theorem cosine_inverse (t:ℝ):cosineLine u.windowWeight t=u.paired.pulse t:=by
  have h:=integral_re (u.paired.term_int t)
  rw [←inverse,←pulse_read] at h
  let F:=fun q:ℝ=>u.val q^2*cos (q*t)
  have e:(∫ y,F (2*π*y))=u.paired.pulse t:=by
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards with y
    change F (2*π*y)=(u.paired.term t y).re
    simp only [F,term,cycles_eval,carrier_inner,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,Complex.exp_ofReal_mul_I_re,smul_eq_mul,paired,mul_assoc]
    ring
  rw [Measure.integral_comp_mul_left,abs_of_pos (by positivity),smul_eq_mul] at e
  simpa only [cosineLine,windowWeight,timeFactor,one_div,F,mul_assoc,integral_const_mul] using e
end Window

end Magnetic
end Volume
end UV.HeatBulk
