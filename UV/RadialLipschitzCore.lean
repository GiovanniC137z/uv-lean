import UV.RadialLipschitzMass
import UV.OpticalEndpointFormEigen

/-! On the tensor core the form error for testing with the squared weight differs from the localized energy by exactly the gradient term. The density is included once in the physical L² norm. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.Decay.Localization

set_option maxHeartbeats 1300000

open Band
open scoped NNReal
variable {V S:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {π₀:V→ₗ[ℂ] S} {n b:Form V} {d:Chart} {s:ℝ}
variable (p:Regular π₀ n) (q:Fibre b)
  (h:Relative (d.lift π₀) (d.diagonal π₀ n) (d.potential b) s)
  (c:Closed (d.lift π₀) (Yform d π₀ n b s))

variable (W:Weight)

theorem kinetic (x:C V):
    (d.kinetic π₀ (W.applyTo x) (W.applyTo x)).re=
      (d.kinetic π₀ x (W.applyTo (W.applyTo x))).re+mass (deriv W.w) (d.lift π₀ x):=by
  have a:=d.kinetic_int π₀ x (W.applyTo (W.applyTo x))
  have t:(∫ r,⟪deriv (wave π₀ x) r,d.flux π₀ (W.applyTo (W.applyTo x)) r⟫.re ∂dr)=
      (d.kinetic π₀ x (W.applyTo (W.applyTo x))).re:=integral_re a
  have l:Integrable (fun r=>⟪deriv (wave π₀ x) r,d.flux π₀ (W.applyTo (W.applyTo x)) r⟫.re) dr:=a.re
  rw [d.kinetic_re,←t,mass,←integral_add l
    ((bounded_deriv W).integrable (d.lift π₀ x))]
  refine integral_congr_ae ?_
  filter_upwards [d.lift_rep π₀ x,radial_ae] with r e k
  rw [e]
  exact W.kinetic_identity d π₀ x k

include p q in
theorem core_identity (E:ℝ) (x:C V):
    ‖c.z (W.applyTo x)‖^2=
      error c E x (W.applyTo (W.applyTo x))+
      (E+s)*‖d.lift π₀ (W.applyTo x)‖^2+mass (deriv W.w) (d.lift π₀ x):=by
  rw [c.square,error,c.law]
  unfold Yform
  rw [shifted_re,shifted,Complex.add_re,Complex.add_re,Complex.re_ofReal_mul,W.cross,
    Chart.diagonal,Chart.diagonal,Complex.add_re,Complex.add_re,W.commute p.fibre,W.commute q,
    kinetic W x]
  ring

theorem action_core (x:C V):c.j (c.z (W.applyTo x))=(bounded W).act (c.j (c.z x)):=by
  rw [c.test,c.test]
  apply Lp.ext
  filter_upwards [d.lift_rep π₀ x,d.lift_rep π₀ (W.applyTo x),(bounded W).rep (d.lift π₀ x)]
    with r e f l
  rw [f,l,e,Chart.field,Chart.field,W.scalar,Complex.coe_smul]
  exact smul_comm ..


end UV.WilsonForm.Decay.Localization
