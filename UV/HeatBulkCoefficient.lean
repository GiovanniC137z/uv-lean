import UV.HeatBulkPolarize
import UV.HeatBulkTruncate

/-! The centered measurement map defines the whitened covariance operator. Its scaled difference quotient converges on each finite test to the same zero-field Hessian. -/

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

variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)

open scoped Classical
open ContinuousLinearMap


abbrev End:=Input→L[ℝ] Input
def cov (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ):End:=
  if w:weak a hm e<1 then
    let A:=instrument hm e hr hR ha w
    (adjoint A).comp A
  else 0

def quotient (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ):End:=
  (e^2)⁻¹ • (cov hr hR ha hm e-ContinuousLinearMap.id ℝ Input)

theorem cov_inner (w:weak a hm e<1) (x y:Input):
    ⟪cov hr hR ha hm e x,y⟫=⟪photon hr hR ha m e x,photon hr hR ha m e y⟫:=by
  rw [cov,dif_pos w,comp_apply,adjoint_inner_left];rfl

theorem cov_sq (w:weak a hm e<1) (x:Input):
    ⟪cov hr hR ha hm e x,x⟫=observed hr ha m e x:=by
  rw [cov_inner hr hR ha hm e w,real_inner_self_eq_norm_sq,measured]

theorem symmetry (x y:Input):
    ⟪quotient hr hR ha hm e x,y⟫=⟪x,quotient hr hR ha hm e y⟫:=by
  by_cases h:weak a hm e<1
  · rw [quotient,smul_apply,smul_apply,real_inner_smul_left,real_inner_smul_right,
      sub_apply,sub_apply,inner_sub_left,inner_sub_right,id_apply,id_apply,
      cov_inner hr hR ha hm e h,real_inner_comm (cov hr hR ha hm e y) x,cov_inner hr hR ha hm e h,real_inner_comm]
  simp [quotient,cov,h,real_inner_smul_left,real_inner_smul_right]

theorem residual (w:weak a hm e≤1/8) (ne:e≠0) (t:Finset Key) (v:Sample):
    |⟪quotient hr hR ha hm e (trunc t v),trunc t v⟫-jacobi (m:=m) hr ha t v|≤
      constant a hm*e^2*‖trunc t v‖^2:=by
  rw [quotient,smul_apply,real_inner_smul_left,sub_apply,inner_sub_left,id_apply,
    cov_sq hr hR ha hm e (by linarith),real_inner_self_eq_norm_sq,clip_read,trunc_norm]
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero ne)
  rw [←abs_of_pos (sq_pos_of_ne_zero ne),←abs_mul,abs_of_pos (sq_pos_of_ne_zero ne),mul_sub,
    mul_inv_cancel_left₀ (pow_ne_zero _ ne)]
  exact (uniform_four hr hR ha hm e t v w).trans_eq (by ring)

end Volume
end UV.HeatBulk
