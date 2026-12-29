import UV.OpticalEndpointFormBottom

/-! Equality at the variational bottom gives a graph eigenvector. The same variational inequality places the entire resolvent spectrum below the inverse shifted ground value. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {ι:D→ₗ[ℂ] X} {q:D→D→ℂ} {μ:ℝ}
variable [CompleteSpace X] (c:Closed ι q) (a:Trial ι q) (f:Bottom ι q μ)

open ContinuousLinearMap
def Minimal (c:Closed ι q) (μ:ℝ) (y:c.Y):Prop:=‖y‖^2=μ*‖c.j y‖^2

include a f
omit [CompleteSpace X] in
theorem pos:1≤μ:=
  f.compare fun x h=>by simpa only [h,one_pow] using a.lower x

omit [CompleteSpace X] in
theorem embedding:‖c.j‖≤(√μ)⁻¹:=by
  have h:=zero_lt_one.trans_le (pos a f)
  apply opNorm_le_bound _ (by positivity)
  intro x
  rw [←sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,inv_pow,sq_sqrt h.le,
    inv_mul_eq_div,le_div_iff₀ h,mul_comm]
  exact f.lift c x

theorem resolvent:‖c.R‖≤μ⁻¹:=
  PauliFierz.Spectral.inverse_norm c.j (zero_lt_one.trans_le (pos a f)) (embedding c a f)

theorem extremal {y:c.Y} (z:Minimal c μ y):
    y=adjoint c.j ((μ:ℂ) • c.j y):=by
  have u:=zero_lt_one.trans_le (pos a f)
  let v:=adjoint c.j ((μ:ℂ) • c.j y)
  have d:‖v‖≤(√μ)⁻¹*(μ*‖c.j y‖):=by
    apply ((adjoint c.j).le_opNorm _).trans
    rw [adjoint.norm_map,norm_smul,Complex.norm_real,Real.norm_of_nonneg u.le]
    exact mul_le_mul_of_nonneg_right (embedding c a f) (by positivity)
  have k:=pow_le_pow_left₀ (norm_nonneg _) d 2
  rw [mul_pow,inv_pow,sq_sqrt u.le,mul_pow,show μ⁻¹*(μ^2*‖c.j y‖^2)=μ*‖c.j y‖^2 by field_simp] at k
  have t:⟪y,v⟫.re=μ*‖c.j y‖^2:=by
    unfold v
    rw [adjoint_inner_right,inner_smul_right,Complex.re_ofReal_mul,
      norm_sq_eq_re_inner (𝕜:=ℂ)]
    rfl
  have p:‖y-v‖^2=‖y‖^2-2*⟪y,v⟫.re+‖v‖^2:=norm_sub_sq (𝕜:=ℂ) _ _
  unfold Minimal at z
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith only [p,t,z,k]) (sq_nonneg _))))

theorem ground_graph (s:ℝ) {y:c.Y} (z:Minimal c μ y):
    c.graph s (c.j y) ((μ-s) • c.j y):=by
  rw [Closed.graph,←add_smul,sub_add_cancel,←Complex.coe_smul]
  exact congrArg c.j (extremal c a f z).symm

end Lowest

end UV.WilsonForm
