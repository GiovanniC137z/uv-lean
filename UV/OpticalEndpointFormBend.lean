import UV.OpticalEndpointFormMultiplier

/-! An explicit uniform bound for each fixed smooth multiplier on the closed form. This permits variational testing by squares without presupposing a classical eigenfunction. -/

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
variable (p:Regular π₀ n) (h:Relative (d.lift π₀) (d.diagonal π₀ n) (d.potential b) s)
  (c:Closed (d.lift π₀) (shifted (d.lift π₀) (d.diagonal π₀ n) (d.potential b) s))

namespace Weight
include p h
theorem graph_bound (W:Weight) (x:C V):
    ‖c.z (W.applyTo x)‖^2≤(10+2*s)*W.D^2*‖c.z x‖^2:=by
  have a:=h.1
  have y (v:C V):0≤(d.potential n v v).re:=by
    rw [d.potential_re p.fibre]
    exact integral_nonneg_of_ae (radial_ae.mono fun _ k=>mul_nonneg (d.pos k).le (p.2.2.2 _ k _))
  have u:=principal_lower h x
  have v:=(abs_le.mp (h.2 (W.applyTo x))).2
  rw [Chart.diagonal,Complex.add_re] at u v
  rw [c.square,c.square,shifted_re,Chart.diagonal,Complex.add_re]
  have k:=d.kinetic_pos π₀ x
  have r:=y x
  have m:=W.mass_bound π₀ d x
  have g:=W.energy_bound π₀ d x
  have q:=W.diag_bound d p x
  have l:‖d.lift π₀ x‖^2≤(shifted (d.lift π₀) (d.diagonal π₀ n) (d.potential b) s x x).re:=
    by linarith
  linarith only [v,g,q,m,mul_le_mul_of_nonneg_left m (show 0≤s by linarith),
    mul_le_mul_of_nonneg_left u (sq_nonneg W.D),
    mul_le_mul_of_nonneg_left l (sq_nonneg W.D),
    mul_le_mul_of_nonneg_left l (show 0≤s*W.D^2 by have z:0≤s:=zero_le_one.trans a; exact mul_nonneg z (sq_nonneg _)),
    mul_nonneg (sq_nonneg W.D) r,mul_nonneg (sq_nonneg W.D) k,mul_nonneg (sq_nonneg W.D)
      (sq_nonneg ‖d.lift π₀ x‖),sq_nonneg ‖d.lift π₀ (W.applyTo x)‖]
end Weight

end Decay

end UV.WilsonForm
