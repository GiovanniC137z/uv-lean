import UV.OpticalEndpointFormTrap

/-! Multiplying a scalar radial wave by r² puts it in ordinary H¹ with a derivative cost controlled by the quartic kinetic form, even at angular index zero. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band


abbrev scalar :ℂ→ₗ[ℂ] ℂ:=LinearMap.id
abbrev rad (d:Chart):=d.lift scalar

def scaled (x:C ℂ) (r:ℝ):=r^2 • wave scalar x r
def velocity (x:C ℂ) (r:ℝ):=r^2 • deriv (wave scalar x) r+(2*r) • wave scalar x r
theorem scaled_derivative (x:C ℂ) (r:ℝ): HasDerivAt (scaled x) (velocity x r) r:=by
  have p:HasDerivAt (fun t:ℝ=>t^2) (2*r) r:=by simpa using (hasDerivAt_id' r).pow 2
  exact p.smul (wave_deriv scalar x r)
theorem velocity_c (x:C ℂ):Continuous (velocity x):=
  ((continuous_id.pow 2).smul (contDiff_infty_iff_deriv.mp
    (wave_smooth scalar x)).2.continuous).add
    ((continuous_const.mul continuous_id).smul (wave_smooth scalar x).continuous)

theorem velocity_bound (x:C ℂ) (r:ℝ):
    ‖velocity x r‖^2≤2*(r^4*‖deriv (wave scalar x) r‖^2)+8*(r^2*‖wave scalar x r‖^2):=by
  have k (x y:ℂ):‖x+y‖^2≤2*‖x‖^2+2*‖y‖^2:=by
    linarith only [twice x y,sq_nonneg ‖x-y‖]
  refine (k _ _).trans ?_
  rw [norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  exact le_of_eq (by ring)

theorem velocity_price (d:Chart) (x:C ℂ):
    d.lo*(∫ r,‖velocity x r‖^2 ∂dr)≤6*(d.kinetic scalar x x).re:=by
  have i:=Chart.integral_cont ((continuous_id.pow 4).mul
    ((contDiff_infty_iff_deriv.mp (wave_smooth scalar x)).2.continuous.norm.pow 2))
  have j:=Chart.integral_cont ((continuous_id.pow 2).mul
    ((wave_smooth scalar x).continuous.norm.pow 2))
  have a:=integral_mono (Chart.integral_cont ((velocity_c x).norm.pow 2))
    ((i.const_mul 2).add (j.const_mul 8)) (velocity_bound x)
  simp only [Pi.add_apply] at a
  rw [integral_add (i.const_mul 2) (j.const_mul 8),integral_const_mul,integral_const_mul] at a
  have b:=integral_mono_ae (i.const_mul d.lo) (d.kinetic_cost_int scalar x)
    (radial_ae.mono fun r h=>by
      dsimp;rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (d.lower r h) (sq_nonneg _))
  rw [integral_const_mul,←d.kinetic_re] at b
  have l:=d.lp.le
  dsimp at a b
  linarith only [mul_le_mul_of_nonneg_left a l,
    mul_le_mul_of_nonneg_left (Chart.hardy_test scalar x) l,b,d.kinetic_pos scalar x]

end Lowest

end UV.WilsonForm
