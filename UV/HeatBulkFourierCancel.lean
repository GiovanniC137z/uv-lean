import UV.HeatBulkFourier

/-! Integration by parts in each sector-plane direction. The polynomial insertion cancels the detector multiplier even at zero momentum. -/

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
open scoped Classical
namespace Fourier
variable (p:V) (r:ℝ) (f:Scalar)

theorem first (i:Fin 4):
    listen p r (d i f)=-(p i*listen p (r+π/2) f):=by
  have A:Integrable (fun x=>p i*tone p (r+π/2) x*f x):=by
    simpa only [mul_assoc] using (tone_int p (r+π/2) f).const_mul (p i)
  have e:=integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B:=ContinuousLinearMap.mul ℝ ℝ) (μ:=volume)
    (f:=tone p r) (g:=⇑f) (f':=fun x=>p i*tone p (r+π/2) x) (g':=⇑(d i f))
    A (tone_int p r _) (tone_int p r _) (line p r i)
    (fun x=>(f.hasFDerivAt x).hasLineDerivAt _)
  change listen p r (d i f) = - ∫ x,p i*tone p (r+π/2) x*f x at e
  simpa only [listen,mul_assoc,integral_const_mul] using e

theorem next (i:Fin 4):
    listen p r (d i (d i f))=-(p i)^2*listen p r f:=by
  have t:listen p (r+π/2+π/2) f= -listen p r f:=by
    rw [listen,listen,←integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    simp only [tone,←add_assoc,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,neg_mul]
  rw [first,first,t];ring

theorem minus (g:Scalar):listen p r (f-g)=listen p r f-listen p r g:=by
  simp only [listen,SchwartzMap.sub_apply,mul_sub]
  exact integral_sub (tone_int ..) (tone_int ..)

theorem factor:listen p r (helm f)=(1+‖p‖^2)*listen p r f:=by
  simp only [helm_eq,minus,next,EuclideanSpace.norm_sq_eq,Fin.sum_univ_four,Real.norm_eq_abs,sq_abs]
  ring

theorem cancel:Lattice.smooth p*listen p r (restore f)=listen p r f:=by
  simp only [restore_eq,factor,Lattice.smooth]
  field_simp

end Fourier
end Volume
end UV.HeatBulk
