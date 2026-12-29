import UV.OpticalEndpointFormMultiplier

/-! Radial localization on the literal tensor core. The only mismatch is the square of the derivative of the multiplier. -/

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
theorem balance (x y:S) (a b:ℝ) :
    ‖(a:ℂ) • y+(b:ℂ) • x‖^2=
      ⟪y,(a:ℂ) • ((a:ℂ) • y+(b:ℂ) • x)+(b:ℂ) • ((a:ℂ) • x)⟫.re+b^2*‖x‖^2:=by
  have h:⟪x,y⟫.re=⟪y,x⟫.re:=by rw [←inner_conj_symm y x,Complex.conj_re]
  have t (u:S):‖u‖^2=⟪u,u⟫.re:=norm_sq_eq_re_inner (𝕜:=ℂ) _
  simp only [t,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,Complex.add_re,Complex.re_ofReal_mul,h]
  ring

theorem kinetic_identity (d:Chart) (π₀:V→ₗ[ℂ] S) (x:C V) {r:ℝ} (a:r∈interval):
    d.f r*‖deriv (wave π₀ (W.applyTo x)) r‖^2=
    ⟪deriv (wave π₀ x) r,d.flux π₀ (W.applyTo (W.applyTo x)) r⟫.re+
    (deriv W.w r)^2*‖d.field π₀ x r‖^2:=by
  rw [Chart.flux,←Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul,
    W.slope_at π₀ (W.applyTo x) a,W.scalar,W.slope_at π₀ x a,balance,Chart.field,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_sqrt (d.pos a).le]
  ring

theorem move (p:Fibre n) (x:C V) (r:ℝ):
    n r (x.val r) ((W.applyTo (W.applyTo x)).val r)=
      n r ((W.applyTo x).val r) ((W.applyTo x).val r):=by
  change n r (x.val r) ((W.w r:ℂ) • ((W.applyTo x).val r))=
    n r ((W.w r:ℂ) • (x.val r)) ((W.applyTo x).val r)
  rw [(p.pair r).right_smul,(p.pair r).scale,Complex.conj_ofReal]

theorem commute (p:Fibre n) (x:C V) (d:Chart):
    d.potential n x (W.applyTo (W.applyTo x))=d.potential n (W.applyTo x) (W.applyTo x):=by
  simp only [Chart.potential,Chart.insert,W.move p]
end Weight

end Decay

end UV.WilsonForm
