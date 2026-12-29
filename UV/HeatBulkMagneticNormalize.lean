import UV.HeatBulkMagneticBladeWeight

/-! A nonvanishing curl fixes the normalization in the physical spatial Fourier measure. Rescaling the spatial potential leaves its support and reality unchanged. -/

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

namespace Window
variable (g:Window S)
def scaled (s:ℝ):Window S where
  val k:=s*g.val k
  smooth:=contDiff_const.mul g.smooth
  compact:=g.compact.comp_left (g:=fun y=>s*y) (by simp)
  even _:=congrArg _ (g.even _)

theorem scale_weight (s:ℝ):(g.scaled s).weight k=s^2*g.weight k:=by
  change spatialFactor*‖(s*g.val k) • blade k‖^2=s^2*(spatialFactor*‖g.val k • blade k‖^2)
  rw [mul_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem weight_pos (p:g.val k≠0) (z:k 0≠0):0<g.weight k:=by
  have h:blade k≠0:=fun r=>z (neg_eq_zero.mp ((blade_second k).symm.trans
    (congrArg (fun x:V=>x 2) r)))
  exact mul_pos spatial_pos (pow_pos (norm_pos_iff.mpr (smul_ne_zero p h)) _)

theorem normalizes (p:g.val k≠0) (z:k 0≠0):
    ∃ s:ℝ,0<s ∧ (∫ y,(g.scaled s).weight y)=1:=by
  let a:=∫ y,g.weight y
  have t:0<a:=integral_pos_of_integrable_nonneg_nonzero g.w_ct g.w_int
    (fun y=>g.w_nn y) (g.weight_pos k p z).ne'
  refine ⟨(√a)⁻¹,by positivity,?_⟩
  simp only [scale_weight,integral_const_mul,inv_pow,Real.sq_sqrt t.le]
  exact inv_mul_cancel₀ t.ne'
end Window

end Magnetic
end Volume
end UV.HeatBulk
