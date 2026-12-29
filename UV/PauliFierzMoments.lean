import UV.PauliFierzPush
import UV.PauliFierzInverse

/-! Mass, first moment and every translated second moment by functional calculus. No vacuum eigenvalue or discrete spectrum assumption. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz.Spectral

set_option maxHeartbeats 1300000

open ContinuousLinearMap
variable {X:Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
variable {A:X →L[ℂ] X} (a:IsSelfAdjoint A) (u:X)

theorem law_test (hd:DenseRange A) {f g:ℝ→ℝ} (m:Measurable f)
    (c:Continuous g) (h:∀ t:ℝ,t∈spectrum ℝ A→t≠0→f t⁻¹=g t):
    Integrable f (energyLaw a u) ∧
    (∫ E,f E ∂energyLaw a u)=⟪A u,cfc g A (A u)⟫.re:=by
  have q:=physical_integral a u hd m (continuous_id.mul (c.mul continuous_id))
    (fun t ht h0=>by rw [h t ht h0,id];ring)
  rw [cfc_mul (id:ℝ→ℝ) (fun t=>g t*id t) A continuous_id.continuousOn
      (c.mul continuous_id).continuousOn,
    cfc_mul g id A c.continuousOn continuous_id.continuousOn,
    cfc_id ℝ A a,mul_apply,mul_apply,←swap a] at q
  exact q

theorem prob (hd:DenseRange A) (h:‖A u‖=1):IsProbabilityMeasure (energyLaw a u):=by
  have b:=(law_test a u hd (f:=fun _=>1) (g:=fun _=>1)
    measurable_const continuous_const (fun _ _ _=>rfl)).2
  rw [integral_const,smul_eq_mul,mul_one,cfc_const _ _ a,map_one,one_apply] at b
  rw [isProbabilityMeasure_iff,←ENNReal.toReal_eq_one_iff]
  exact b.trans ((inner_self_eq_norm_sq (𝕜:=ℂ) _).trans (by rw [h,one_pow]))

theorem first (hd:DenseRange A):
    Integrable (fun E:ℝ=>E) (energyLaw a u) ∧
    (∫ E,E ∂energyLaw a u)=⟪A u,u⟫.re:=by
  have b:=physical_integral a u hd (f:=fun E=>E) measurable_id continuous_id
    (fun t _ hn=>by rw [id];field_simp)
  rw [cfc_id ℝ A a,←swap a] at b
  exact b

theorem second (hd:DenseRange A) (c:ℝ):
    Integrable (fun E=>(E-c)^2) (energyLaw a u) ∧
    (∫ E,(E-c)^2 ∂energyLaw a u)=‖u-c • A u‖^2:=by
  let g:=fun t:ℝ=>1-c*t
  have cg:Continuous g:=by unfold g;fun_prop
  have z:=physical_integral a u hd (f:=fun E=>(E-c)^2) (by fun_prop) (cg.pow 2)
    (fun t _ hn=>by unfold g;field_simp)
  have v:cfc g A u=u-c • A u:=by
    rw [show g=(fun x=>1-c*id x) from rfl,cfc_sub (fun _=>1) (fun x=>c*id x) A
      continuous_const.continuousOn (continuous_const.mul continuous_id).continuousOn,
      cfc_const _ _ a,map_one,cfc_const_mul c id A continuous_id.continuousOn,cfc_id ℝ A a,
      sub_apply,one_apply,smul_apply]
  rw [cfc_pow g 2 A cg.continuousOn a,sq,mul_apply,←swap (A:=cfc g A) IsSelfAdjoint.cfc,v] at z
  exact ⟨z.1,z.2.trans (inner_self_eq_norm_sq (𝕜:=ℂ) _)⟩

end UV.PauliFierz.Spectral
