import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! An explicit conformal change of variables for the Poisson
formula. The circle is parametrized by twice the arctangent so
the point at infinity has no finite parameter. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open Metric
def cay (w : ℂ) : ℂ := I*(1-w)/(1+w)
def angle (t : ℝ) : ℝ := 2*Real.arctan t
def cauchy (t : ℝ) : ℝ := (1+t^2)⁻¹

theorem cay_denom {w : ℂ} (hw : ‖w‖<1) : 1+w≠0 := by
  intro h
  have hh : w= -1 := by linear_combination h
  simp [hh] at hw

theorem cay_above {w : ℂ} (hw : ‖w‖<1) : 0<(cay w).im := by
  have hh : (cay w).im=(1-‖w‖^2)/Complex.normSq (1+w) := by
    rw [cay,div_im,←Complex.normSq_eq_norm_sq w]
    simp only [add_re,add_im,sub_re,sub_im,one_re,one_im,mul_re,mul_im,I_re,I_im]
    rw [Complex.normSq_apply w]
    ring
  rw [hh]
  exact div_pos (by nlinarith [norm_nonneg w]) (Complex.normSq_pos.mpr (cay_denom hw))

theorem cay_diff {z : ℂ} (h : 1+z≠0) : DifferentiableAt ℂ cay z := by
  unfold cay
  fun_prop (disch:=assumption)

theorem circle_code (t : ℝ) :
    circleMap 0 1 (angle t) * (1-(t:ℂ)*I)=1+(t:ℂ)*I := by
  let w := (Real.arctan t:ℂ)*I
  have he : circleMap 0 1 (angle t) = Complex.exp w*Complex.exp w := by
    rw [←Complex.exp_add]
    simp only [circleMap,angle,w,Complex.ofReal_one,zero_add,one_mul,Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring_nf
  have hu : Real.sqrt (1+t^2)≠0 := by positivity
  have hc : (Real.sqrt (1+t^2))^2=1+t^2 := Real.sq_sqrt (by positivity)
  rw [he]
  apply Complex.ext <;>
    simp only [w,mul_re,mul_im,sub_re,sub_im,add_re,add_im,I_re,I_im,one_re,one_im,
      ofReal_re,ofReal_im,exp_ofReal_mul_I_re,exp_ofReal_mul_I_im,Real.sin_arctan,Real.cos_arctan] <;>
    field_simp <;> ring_nf <;> nlinarith [congrArg (fun x : ℝ => t*x) hc]

theorem circle_away (t : ℝ) : 1+circleMap 0 1 (angle t)≠0 := by
  intro h
  have hf := circle_code t
  have hg : circleMap 0 1 (angle t) = -1 := by linear_combination h
  rw [hg] at hf
  have hh : (2:ℂ)=0 := by linear_combination -hf
  exact two_ne_zero hh

theorem cay_circle (t : ℝ) : cay (circleMap 0 1 (angle t))=t := by
  rw [cay,div_eq_iff (circle_away t)]
  have h := circle_code t
  have hi : I^2= -1 := I_sq
  linear_combination -I * h - (t:ℂ)*(1+circleMap 0 1 (angle t))*hi

def liftPoint (x y a : ℝ) (z : ℂ) := (x:ℂ)+(a:ℂ)*I+(y:ℂ)*cay z

theorem lifted_above {y a : ℝ} (x : ℝ) (hy : 0<y) (ha : 0<a) {z : ℂ}
    (hz : ‖z‖<1) : 0<(liftPoint x y a z).im := by
  simp only [liftPoint,add_im,mul_im,ofReal_re,ofReal_im,I_im,zero_mul,add_zero,zero_add,mul_one]
  exact add_pos ha (mul_pos hy (cay_above hz))

theorem lift_zero (x y a : ℝ) : liftPoint x y a 0 = (x:ℂ)+((y+a:ℝ):ℂ)*I := by
  simp [liftPoint,cay]
  ring

theorem lift_circle (x y a t : ℝ) :
    liftPoint x y a (circleMap 0 1 (angle t)) = ((x+y*t:ℝ):ℂ)+(a:ℂ)*I := by
  rw [liftPoint,cay_circle,Complex.ofReal_add,Complex.ofReal_mul]
  ring

end UV.ParityFinish
