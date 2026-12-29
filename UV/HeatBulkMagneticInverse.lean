import UV.HeatBulkMagneticBump
import UV.CompletionRootMagneticPhysicalFourier

/-! Use the physical angular-frequency convention. Real even smooth compact windows give actual inverse Schwartz functions with a pointwise transform identity. -/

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

def cycles (f:Window E):SchwartzMap E ℂ:=by
  let c:=2*π
  let g:=fun y:E=>(f.val (c • y):ℂ)
  have q:HasCompactSupport (fun y:E=>f.val (c • y)):=
    f.compact.comp_homeomorph (Homeomorph.smulOfNeZero c (by unfold c;positivity))
  have h:HasCompactSupport g:=q.comp_left (g:=Complex.ofReal) (by simp)
  exact h.toSchwartzMap (Complex.ofRealCLM.contDiff.comp (f.smooth.comp
    (contDiff_const.smul contDiff_id)))
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cycles_eval (y:E):f.cycles y=(f.val ((2*π) • y):ℂ):=rfl
def wave:SchwartzMap E ℂ:=(SchwartzMap.fourierTransformCLE ℂ).symm f.cycles

theorem forward (k:E):physicalFourierIntegral f.wave k=f.val k:=by
  rw [physicalFourierIntegral_eq_cycles]
  have h:=congrArg (fun g:SchwartzMap E ℂ=>g ((2*π)⁻¹ • k))
    ((SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply f.cycles)
  change 𝓕 (⇑f.wave) ((2*π)⁻¹ • k)=f.cycles ((2*π)⁻¹ • k) at h
  rw [h,cycles_eval,smul_smul,mul_inv_cancel₀ (by positivity:2*π≠0),one_smul]

def term (x y:E):ℂ:=Complex.exp ((2*π*⟪y,x⟫:ℝ)*Complex.I)*f.cycles y
theorem inverse (x:E):f.wave x=∫ y,f.term x y:=by
  rw [wave,SchwartzMap.fourierTransformCLE_symm_apply]
  change 𝓕⁻ (⇑f.cycles) x=_
  rw [Real.fourierIntegralInv_eq']
  rfl

theorem reality (x:E):conj (f.wave x)=f.wave x:=by
  rw [inverse,←integral_conj]
  refine (integral_congr_ae ?_).trans (integral_neg_eq_self (f.term x) volume)
  filter_upwards with y
  simp only [term,cycles_eval,map_mul,Complex.conj_ofReal,←Complex.exp_conj,Complex.conj_I,
    inner_neg_left,smul_neg,f.even,mul_neg,Complex.ofReal_neg,neg_mul]

end Window

end Magnetic
end Volume
end UV.HeatBulk
