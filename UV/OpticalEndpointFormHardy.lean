import UV.OpticalEndpointFormParts

/-! The quartic Hilbert-valued Hardy inequality controls every uniformly comparable smooth positive radial profile in the original density. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open scoped ComplexInnerProductSpace
variable {V S:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {π₀:V→ₗ[ℂ] S}

namespace Chart
variable (d:Chart)

def hard := 4*d.hi/(9*d.lo)
theorem hard_pos:0<d.hard:=by have a:=d.hp;have b:=d.lp;unfold hard;positivity

variable (π₀)
theorem kinetic_cost_int (x:C V):Integrable (fun r=>d.f r*‖deriv (wave π₀ x) r‖^2) dr:=by
  apply (d.kinetic_int π₀ x x).re.congr
  filter_upwards with r
  rw [flux,←Complex.coe_smul,inner_smul_right,norm_sq_eq_re_inner (𝕜:=ℂ)]
  exact Complex.re_ofReal_mul ..
theorem mass_int (x:C V):Integrable (fun r=>d.f r*‖wave π₀ x r‖^2) dr:=by
  have a:=(memLp_two_iff_integrable_sq_norm (d.field_mem π₀ x).1).mp (d.field_mem π₀ x)
  apply a.congr
  filter_upwards [radial_ae] with r h
  rw [field,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_sqrt (d.pos h).le]

theorem hardy_test (x:C V):
    (∫ r,r^2*‖wave π₀ x r‖^2 ∂dr)≤(4/9:ℝ)*∫ r,r^4*‖deriv (wave π₀ x) r‖^2 ∂dr:=by
  letI : InnerProductSpace ℝ S:=InnerProductSpace.rclikeToReal ℂ S
  have h:wave π₀ x 1=0:=Function.notMem_support.mp fun e=>
    (lt_irrefl (1:ℝ)) (wave_support π₀ x (subset_closure e)).2
  have b:=NeutralTipMaxwell.quartic_radial_hardy (wave_deriv π₀ x)
    (contDiff_infty_iff_deriv.mp (wave_smooth π₀ x)).2.continuous h
  rw [to_closed_interval,to_closed_interval] at b;exact b

theorem hardy_control (x:C V):
    d.hi*(∫ r,r^2*‖wave π₀ x r‖^2 ∂dr)≤d.hard*(d.kinetic π₀ x x).re:=by
  have l:=integral_mono_ae (μ:=dr)
    (integral_cont (show Continuous (fun r:ℝ=>d.lo*(r^4*‖deriv (wave π₀ x) r‖^2)) from
      continuous_const.mul ((continuous_id.pow 4).mul
        ((contDiff_infty_iff_deriv.mp (wave_smooth π₀ x)).2.continuous.norm.pow 2))))
    (d.kinetic_cost_int π₀ x) (radial_ae.mono fun r h=>by
      dsimp;rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (d.lower r h) (sq_nonneg _))
  rw [integral_const_mul,←d.kinetic_re] at l
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l d.hard_pos.le)
  have a:=d.lp
  rw [←mul_assoc d.hard,show d.hard*d.lo=d.hi*(4/9) by unfold hard;field_simp,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hardy_test π₀ x) d.hp.le


end Chart

end UV.WilsonForm
