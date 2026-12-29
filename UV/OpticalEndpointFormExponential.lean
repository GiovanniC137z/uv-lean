import UV.OpticalEndpointFormWeight

/-! Regularized Agmon weights on the open radial interval. Each fixed regularization has a bounded derivative, and the comparison with the centrifugal barrier is independent of the regularization. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Decay
open Band
variable {c ε:ℝ}

def ag (c ε r:ℝ):=exp (c/(r+ε)^3)

theorem ag_deriv (c:ℝ) {r:ℝ} (hr:0<r) (h:0<ε):
    deriv (ag c ε) r=ag c ε r*(-3*c/(r+ε)^4):=by
  have t:=(hasDerivAt_const r c).div (((hasDerivAt_id' r).add_const ε).pow 3) (pow_ne_zero 3 (add_pos hr h).ne')
  have f:=t.exp.deriv
  refine f.trans ?_
  simp only [ag,Pi.div_apply,Pi.pow_apply]
  congr 1
  field_simp
  ring

theorem ag_cap (a:0≤c) {r δ:ℝ} (l:0<δ) (k:δ≤r+ε):
    ag c ε r≤exp (c/δ^3):=exp_le_exp.mpr
  (div_le_div_of_nonneg_left a (by positivity) (pow_le_pow_left₀ l.le k _))

def exponential (a:0≤c) (h:0<ε):Weight where
  w:=ag c ε
  c:=(contDiffOn_const.div ((contDiffOn_id.add contDiffOn_const).pow 3)
    (fun r hr=>by have z:=hr.1; positivity)).exp
  D:=exp (c/ε^3)+exp (c/ε^3)*(3*c/ε^4)
  nn:=by positivity
  value r hr:=by
    rw [abs_of_pos (show 0<ag c ε r from exp_pos _)]
    exact (ag_cap a h (le_add_of_nonneg_left hr.1.le)).trans (le_add_of_nonneg_right (by positivity))
  slope r hr:=by
    have z:=hr.1
    rw [ag_deriv c z h,abs_mul,abs_of_pos (show 0<ag c ε r from exp_pos _),neg_mul,neg_div,abs_neg,abs_of_nonneg
      (show 0≤3*c/(r+ε)^4 by positivity)]
    apply le_add_of_nonneg_of_le (by positivity)
    exact mul_le_mul (ag_cap a h (le_add_of_nonneg_left z.le))
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ h.le (le_add_of_nonneg_left z.le) _))
      (by positivity) (exp_pos _).le

theorem derivative_cost (c:ℝ) (h:0<ε) {r:ℝ} (hr:0<r):
    deriv (ag c ε) r^2≤9*c^2/r^8*ag c ε r^2:=by
  rw [ag_deriv c hr h,mul_pow,div_pow,←pow_mul,
    show (-3*c)^2=9*c^2 by ring,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hr.le (le_add_of_nonneg_right h.le) 8)) (sq_nonneg _)

end Decay

end UV.WilsonForm
