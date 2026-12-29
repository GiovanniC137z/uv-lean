import UV.OpticalEndpointLightMinimum

/-! Euler equation at the variational bottom and compactness of all restrictions. The comparison does not assume a simple lowest level. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Resolution
open UV.WilsonForm UV.WilsonForm.Lowest ContinuousLinearMap
variable {V Z:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace V]

def Level (J:V→L[ℂ] Z) (μ:ℝ) (y:V):Prop:=∀ x,⟪x,y⟫=(μ:ℂ)*⟪J x,J y⟫
def Floor (J:V→L[ℂ] Z) (μ:ℝ):Prop:=1≤μ ∧ ∀ x,μ*‖J x‖^2≤‖x‖^2
variable {J:V→L[ℂ] Z} {μ:ℝ}
theorem attaining [Nontrivial V] (h:Compact J):∃ μ:ℝ,Floor J μ ∧ ∃ y:V,‖J y‖=1 ∧ ‖y‖^2=μ:=by
  obtain ⟨m,u,f⟩:=inf h
  obtain ⟨y,e,g⟩:=attain (channel J) (tight h f) f
  refine ⟨m,⟨u,fun x=>?_⟩,y,e,?_⟩
  · rw [norm_sq_eq_re_inner (𝕜:=ℂ) x]
    exact f.lower _
  rw [Lowest.Minimal,e,one_pow,mul_one] at g
  exact g

omit [CompleteSpace V] in
theorem smaller (f:Floor J μ):‖J‖≤(√μ)⁻¹:=by
  have p:=zero_lt_one.trans_le f.1
  apply opNorm_le_bound _ (by positivity)
  intro x
  rw [←sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,inv_pow,sq_sqrt p.le,
    inv_mul_eq_div,le_div_iff₀ p,mul_comm]
  exact f.2 x

variable [CompleteSpace Z]
theorem equation (f:Floor J μ) {y:V} (g:‖y‖^2=μ*‖J y‖^2):Level J μ y:=by
  have p:=zero_lt_one.trans_le f.1
  let v:=adjoint J ((μ:ℂ) • J y)
  have d:‖v‖≤(√μ)⁻¹*(μ*‖J y‖):=by
    apply ((adjoint J).le_opNorm _).trans
    rw [adjoint.norm_map,norm_smul,Complex.norm_real,Real.norm_of_nonneg p.le]
    exact mul_le_mul_of_nonneg_right (smaller f) (by positivity)
  have b:=pow_le_pow_left₀ (norm_nonneg _) d 2
  rw [mul_pow,inv_pow,sq_sqrt p.le,mul_pow,show μ⁻¹*(μ^2*‖J y‖^2)=μ*‖J y‖^2 by field_simp] at b
  have t (x:V):⟪x,v⟫=(μ:ℂ)*⟪J x,J y⟫:=by unfold v;rw [adjoint_inner_right,inner_smul_right]
  have q:‖y-v‖^2=‖y‖^2-2*⟪y,v⟫.re+‖v‖^2:=norm_sub_sq (𝕜:=ℂ) _ _
  rw [t,Complex.re_ofReal_mul,←RCLike.re_eq_complex_re,←norm_sq_eq_re_inner] at q
  have w:y=v:=sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith only [q,g,b]) (sq_nonneg _))))
  exact fun x=>congrArg (inner ℂ x) w |>.trans (t x)

omit [CompleteSpace V] [CompleteSpace Z] in
theorem restrict (h:Compact J) (U:Submodule ℂ V):Compact (J.comp U.subtypeL):=
  ⟨h.one.comp Subtype.val_injective,fun _=>h.cost _,fun x C c=>h.extract (fun i=>(x i).val) C c⟩

end Resolution

end UV.RadialLight
