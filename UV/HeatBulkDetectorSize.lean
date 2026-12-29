import UV.HeatBulkQuarter
import UV.HeatBulkSuppression
import UV.PhotonLimitLinear

/-! The unsmeared periodization constant and an auxiliary polynomially smoothed detector. This auxiliary smoothing will be canceled on every Schwartz test. -/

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
open Lattice Action PhotonLimit
open scoped Classical
namespace Detector
variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)
variable (k:MeanZeroMode) (x y v w:V)

def mass (hr:0<R):=(√(vol hr))⁻¹
def base (hr:0<R) (k:MeanZeroMode):=mass hr*‖momentum R k‖⁻¹
def factor (hr:0<R) (k:MeanZeroMode):=base hr k*smooth (momentum R k)
def wall (hr:0<R) (k:MeanZeroMode):=factor hr k*√2*(1+‖momentum R k‖)

theorem mass_pos:0<mass hr:=by have:=vol_pos hr;unfold mass;positivity
theorem mass_sq:mass hr^2=(1/R)^4*Lattice.coeff:=by
  rw [mass,inv_pow,Real.sq_sqrt (vol_pos hr).le,vol_eq,Lattice.coeff,mul_pow]
  ring

theorem base_pos:0<base hr k:=mul_pos (mass_pos hr) (inv_pos.mpr (norm_pos_iff.mpr (mom_ne hr k)))
theorem factor_pos:0<factor hr k:=mul_pos (base_pos hr k) (smooth_pos _)
theorem wall_pos:0<wall hr k:=by have:=factor_pos hr k;unfold wall;positivity

theorem wall_id:wall hr k=mass hr*√2*smooth (momentum R k)*(1+‖momentum R k‖⁻¹):=by
  have q:=norm_pos_iff.mpr (mom_ne hr k)
  rw [wall,factor,base]
  field_simp
  ring

def budget:=32*Lattice.coeff
theorem budget_pos:0<budget:=mul_pos (by norm_num) Lattice.coeff_pos

theorem wall_sq:wall hr k^2≤(1/R)^4*(budget*Lattice.guard (momentum R k)):=by
  let p:=momentum R k
  have h:0≤shell p:=by unfold shell;positivity
  have b:smooth p^2≤8*shell p:=(by rw [sq];exact mul_le_of_le_one_right (smooth_pos p).le (smooth_small p):smooth p^2≤smooth p).trans (smooth_le p)
  have g:(1+‖p‖⁻¹)^2≤2*(1+‖p‖⁻¹^2):=by nlinarith [sq_nonneg (1-‖p‖⁻¹)]
  have t:=mul_le_mul b g (sq_nonneg _) (by positivity)
  have :=Lattice.coeff_pos
  rw [wall_id,mul_pow,mul_pow,mul_pow,mass_sq,Real.sq_sqrt (by norm_num)]
  unfold budget Lattice.guard
  unfold p at t
  linarith only [mul_le_mul_of_nonneg_left t (by positivity:0≤(1/R)^4*Lattice.coeff)]

end Detector
end Volume
end UV.HeatBulk
