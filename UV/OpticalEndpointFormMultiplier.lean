import UV.OpticalEndpointFormWeight

/-! A bounded radial multiplier acts continuously in the graph norm. The estimates keep the Coulomb and other diagonal terms positive. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Decay
open Band
variable {V S:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {π₀:V→ₗ[ℂ] S} {n b:Form V} {d:Chart} {s:ℝ}

namespace Weight
variable (W:Weight)
theorem scaled_potential (p:Fibre n) (x:C V) (r:ℝ):
    (n r ((W.applyTo x).val r) ((W.applyTo x).val r)).re=
      W.w r^2*(n r (x.val r) (x.val r)).re:=by
  change (n r ((W.w r:ℂ) • _) ((W.w r:ℂ) • _)).re=_
  rw [(p.pair r).scale,(p.pair r).right_smul,Complex.conj_ofReal,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,sq,mul_assoc]

theorem diag_bound (d:Chart) (p:Regular π₀ n) (x:C V):
    (d.potential n (W.applyTo x) (W.applyTo x)).re≤W.D^2*(d.potential n x x).re:=by
  rw [d.potential_re p.fibre,d.potential_re p.fibre,←integral_const_mul]
  refine integral_mono_ae (d.potential_int p.fibre _) ((d.potential_int p.fibre _).const_mul _)
    (radial_ae.mono fun r h=>?_)
  dsimp only
  rw [W.scaled_potential p.fibre,mul_left_comm]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((W.value r h).trans (le_abs_self _)))
    (mul_nonneg (d.pos h).le (p.2.2.2 r h _))

variable (d π₀)
theorem mass_bound (x:C V):
    ‖d.lift π₀ (W.applyTo x)‖^2≤W.D^2*‖d.lift π₀ x‖^2:=by
  rw [d.mass,d.mass,←integral_const_mul]
  refine integral_mono_ae (d.mass_int _ _) ((d.mass_int _ _).const_mul _)
    (radial_ae.mono fun r h=>?_)
  dsimp only
  rw [W.scalar,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_left_comm]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((W.value r h).trans (le_abs_self _)))
    (mul_nonneg (d.pos h).le (sq_nonneg _))

theorem speed_bound (x:C V) {r:ℝ} (h:r∈interval):
    ‖deriv (wave π₀ (W.applyTo x)) r‖^2≤
      2*W.D^2*(‖deriv (wave π₀ x) r‖^2+‖wave π₀ x r‖^2):=by
  rw [W.slope_at π₀ x h]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  apply (pow_le_pow_left₀ (by positivity)
    (add_le_add (mul_le_mul_of_nonneg_right (W.value r h) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (W.slope r h) (norm_nonneg _))) 2).trans
  nlinarith only [sq_nonneg (W.D*‖deriv (wave π₀ x) r‖-W.D*‖wave π₀ x r‖)]

theorem energy_bound (x:C V):
    (d.kinetic π₀ (W.applyTo x) (W.applyTo x)).re≤
      2*W.D^2*((d.kinetic π₀ x x).re+‖d.lift π₀ x‖^2):=by
  have u:=d.kinetic_cost_int π₀ x
  have v:=d.mass_int π₀ x
  rw [d.kinetic_re,d.kinetic_re,d.mass,←integral_add u v,←integral_const_mul]
  refine integral_mono_ae (d.kinetic_cost_int _ _) ((u.add v).const_mul _)
    (radial_ae.mono fun r h=>?_)
  dsimp only
  rw [←mul_add,mul_left_comm (2*_)]
  exact mul_le_mul_of_nonneg_left (W.speed_bound π₀ x h) (d.pos h).le
end Weight

end Decay

end UV.WilsonForm
