import UV.HeatBulkMagneticSpacePhase
import UV.HeatBulkMagneticApproximate

/-! Positive-time and negative-time translates differ only in their signed carrier phase. -/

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

variable (n:ℕ) (s r:ℝ)
theorem sine_vanish:(∫ t,pulse n t*sin (t*q))=0:=by
  have z:=integral_neg_eq_self (fun t=>pulse n t*sin (t*q)) volume
  simp only [pulse_even,neg_mul,Real.sin_neg,mul_neg,integral_neg] at z
  linarith

theorem time_phase:
    (∫ t,pulse n t*cos (t*q+r))=mode n q*cos r:=by
  have i:Integrable (pulse n):=(pulse n).integrable
  have j:Integrable (fun t=>pulse n t*sin (t*q)):=by
    refine i.norm.mono' (i.aestronglyMeasurable.mul (by fun_prop)) ?_
    filter_upwards with t
    rw [norm_mul,Real.norm_eq_abs (sin _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)
  simp only [Real.cos_add,mul_sub,←mul_assoc]
  rw [integral_sub ((line_int i q).mul_const _) (j.mul_const _),integral_mul_const,
    integral_mul_const,sine_vanish,zero_mul,sub_zero]
  rfl

theorem probe_phase:
    listen (join q k) r (probeAt (pulse n) g s)=mode n q*cos (q*s+r)*g.val k:=by
  let F:=fun x=>tone (join q k) r x*probeAt (pulse n) g s x
  have h:Integrable F:=tone_int ..
  have i:Integrable (fun z:Event=>F (center s+join z.1 z.2)) (volume.prod volume):=
    split_volume.symm.integrable_comp_of_integrable (h.comp_add_left (center s))
  change (∫ x,F x)=_
  rw [←integral_add_left_eq_self _ (center s),←split_volume.symm.integral_comp
    split.symm.measurableEmbedding]
  change (∫ z:Event,F (center s+join z.1 z.2) ∂volume.prod volume)=_
  rw [integral_prod _ i,←time_phase q n (q*s+r),←integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  rw [mul_assoc,←spatial_phase k g (t*q+(q*s+r)),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [F,tone,probeAt,shift_read,product_read,inner_add_right,center,split_inner,
    inner_zero_right,add_zero]
  ring_nf
end TimeTest

end Magnetic
end Volume
end UV.HeatBulk
