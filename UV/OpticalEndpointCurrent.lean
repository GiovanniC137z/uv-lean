import UV.OpticalEndpointIncoming
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The indefinite onsite flux is strictly positive along every incoming column, even with a varying angular character. Removing the free onsite exponential still leaves a positive lower bound. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {m : ℝ} {V : ℝ→ℂ}

def flux (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := ‖y m V t‖^2-‖x m V t‖^2
def mass (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := ‖y m V t‖^2+‖x m V t‖^2
def off (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := (V t*y m V t*conj (x m V t)).re

theorem sq_derivative {f : ℝ→ℂ} {z : ℂ} {t : ℝ} (h : HasDerivAt f z t) :
    HasDerivAt (fun s=>‖f s‖^2) (2*(z*conj (f t)).re) t := by
  have a := h.norm_sq
  change HasDerivAt _ (2*⟪f t,z⟫_ℝ) t at a
  exact a

theorem dx2 (m : ℝ) (v : Continuous V) (t : ℝ) :
    HasDerivAt (fun s=>‖x m V s‖^2)
      (2*(-m*‖x m V t‖^2 + off m V t)) t := by
  convert sq_derivative (dx m v t) using 1
  simp only [off,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im]
  ring

theorem dy2 (m : ℝ) (v : Continuous V) (t : ℝ) :
    HasDerivAt (fun s=>‖y m V s‖^2)
      (2*(m*‖y m V t‖^2 + off m V t)) t := by
  convert sq_derivative (dy m v t) using 1
  simp only [off,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  ring

theorem dflux (m : ℝ) (v : Continuous V) (t : ℝ) :
    HasDerivAt (flux m V) (2*m*mass m V t) t := by
  convert (dy2 m v t).sub (dx2 m v t) using 1
  unfold mass
  ring

theorem dmass (m : ℝ) (v : Continuous V) (t : ℝ) :
    HasDerivAt (mass m V) (2*m*flux m V t+4*off m V t) t := by
  convert (dy2 m v t).add (dx2 m v t) using 1
  unfold flux
  ring

theorem flux_mono (hm : 0<m) (v : Continuous V) : Monotone (flux m V) :=
  monotone_of_hasDerivAt_nonneg (dflux m v) fun t =>
    mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem flux_one (hm : 0<m) (v : Continuous V) {t : ℝ} (ht : 0≤t) :
    1≤flux m V t := by
  have a := flux_mono hm v ht
  simpa only [show flux m V 0=1 by simp [flux,x_zero m v,y_zero m v]] using a

theorem separation (hm : 0<m) (v : Continuous V) {t : ℝ} (ht : 0≤t) :
    ‖x m V t‖<‖y m V t‖ := by
  have a:=flux_one hm v ht
  unfold flux at a
  nlinarith only [a,norm_nonneg (x m V t),norm_nonneg (y m V t)]

theorem flux_grows (hm : 0<m) (v : Continuous V) :
    Monotone (fun t=>exp (-(2*m*t))*flux m V t) := by
  apply monotone_of_hasDerivAt_nonneg (fun t=>
    ((((hasDerivAt_id' t).const_mul (2*m)).neg).exp).mul (dflux m v t))
  intro t
  change 0 ≤ exp (-(2*m*t)) * (-(2*m*1)) * flux m V t +
    exp (-(2*m*t)) * (2*m*mass m V t)
  unfold flux mass
  nlinarith only [mul_nonneg (mul_nonneg (exp_nonneg (-(2*m*t))) hm.le) (sq_nonneg ‖x m V t‖)]

theorem normalized_lower (hm : 0<m) (v : Continuous V) {t : ℝ} (ht : 0≤t) :
    1 ≤ exp (-(m*t))*‖y m V t‖ := by
  have a := flux_grows hm v ht
  have e : flux m V 0=1 := by simp [flux,x_zero m v,y_zero m v]
  dsimp only at a
  rw [e,mul_zero,neg_zero,exp_zero,mul_one] at a
  have z : 1≤(exp (-(m*t))*‖y m V t‖)^2 := by
    rw [mul_pow,sq (exp _),←exp_add,show -(m*t)+ -(m*t)=-(2*m*t) by ring]
    exact a.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (exp_nonneg _))
  nlinarith only [z,mul_nonneg (exp_nonneg (-(m*t))) (norm_nonneg (y m V t))]

end Flow

end UV.OpticalMoment
