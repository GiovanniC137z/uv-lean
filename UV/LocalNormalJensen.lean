import UV.LocalNormalTangent

/-! Exact vacuum Jensen bound from the inverse spectral law, extended to every form vector by density of the adjoint range. Membership of the vacuum in the operator domain is unnecessary. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
open UV.WilsonForm UV.PauliFierz.Spectral ContinuousLinearMap
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  {ι:D→ₗ[ℂ] X} {q:D→D→ℂ}
variable (c:Closed ι q) (a:Trial ι q)


def transfer (s t:ℝ) (u:X):ℝ:=exp (t*s)*⟪u,heat c.R t u⟫.re

include a

theorem form_tangent (y:c.Y) {t:ℝ} (p:0≤t) (b:ℝ):
    exp (-t*b)*((1+t*b)*‖c.j y‖^2-t*‖y‖^2)≤⟪c.j y,heat c.R t (c.j y)⟫.re:=by
  refine (c.adjoint_dense a).induction_on (p:=fun x=>
    exp (-t*b)*((1+t*b)*‖c.j x‖^2-t*‖x‖^2)≤⟪c.j x,heat c.R t (c.j x)⟫.re) y
    (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro u
  have e:⟪c.R u,u⟫.re=‖adjoint c.j u‖^2:=by
    change ⟪c.j (adjoint c.j u),u⟫.re=_
    rw [←adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) _
  have h:=lower_graph c.positive u (c.dense_R a) p b
  rw [e] at h
  exact h

theorem squeeze (v:D) (w:‖ι v‖=1) (s:ℝ) {t:ℝ} (p:0≤t):
    exp (-t*((q v v).re-s))≤transfer c s t (ι v) ∧ transfer c s t (ι v)≤exp (t*s):=by
  have e:=form_tangent c a (c.z v) p (q v v).re
  rw [c.test,c.square,w,one_pow,mul_one,add_sub_cancel_right,mul_one] at e
  unfold transfer
  constructor
  · rw [show -t*((q v v).re-s)=t*s+-t*(q v v).re by ring,exp_add]
    exact mul_le_mul_of_nonneg_left e (exp_pos _).le
  have u:‖heat c.R t (ι v)‖≤1:=(heat_contract _ c.positive _).trans_eq w
  apply mul_le_of_le_one_right (exp_pos _).le
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (by rw [w,one_mul];exact u))


end UV.LocalNormal
