import UV.OpticalEndpointLightVariation

/-! The subspace of form vectors physically orthogonal to any family of eigenstates is closed and invariant under the pulled-back inverse. A missing state gives another normalized eigenvector. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Resolution
open UV.WilsonForm UV.WilsonForm.Lowest ContinuousLinearMap
variable {V Z:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
variable (J:V→L[ℂ] Z) (S:Set Z)

def admitted (z:Z):Prop:=∃ y:V,J y=z ∧ ∃ l₀:ℝ,1≤l₀ ∧ Level J l₀ y
def residual:Submodule ℂ V where
  carrier:={x|∀ z∈S,⟪z,J x⟫=0}
  zero_mem':=by simp
  add_mem':=by
    intro x y a b z hz
    rw [map_add,inner_add_right,a z hz,b z hz,zero_add]
  smul_mem':=by
    intro c x a z hz
    rw [map_smul,inner_smul_right,a z hz,mul_zero]

theorem closed_residual:IsClosed (residual J S:Set V):=by
  change IsClosed {x|∀ z,∀ _:z∈S,⟪z,J x⟫=0}
  simp_rw [setOf_forall]
  exact isClosed_iInter fun _=>isClosed_iInter fun _=>isClosed_eq (by fun_prop) continuous_const

variable [CompleteSpace V] [CompleteSpace Z]
theorem dual_residual (a:S⊆{z|admitted J z}) {z:Z} (e:∀ x∈S,⟪x,z⟫=0):
    adjoint J z∈residual J S:=by
  intro w h
  obtain ⟨y,rfl,m,p,f⟩:=a h
  have g:=f (adjoint J z)
  rw [adjoint_inner_left,inner_eq_zero_symm.mpr (e _ h)] at g
  have l:0<m:=zero_lt_one.trans_le p
  exact inner_eq_zero_symm.mp ((mul_eq_zero.mp g.symm).resolve_left (Complex.ofReal_ne_zero.mpr l.ne'))

theorem reduce (a:S⊆{z|admitted J z}) (h:Compact J) (d:DenseRange J)
    {u:Z} (n:u≠0) (w:∀ v∈S,⟪v,u⟫=0):
    ∃ v:Z,admitted J v ∧ ‖v‖=1 ∧ ∀ z∈S,⟪z,v⟫=0:=by
  have m:adjoint J u≠0:=by
    intro l
    have t:∀ z:Z,⟪z,u⟫=0:=by
      intro z
      refine d.induction_on (p:=fun x=>⟪x,u⟫=0) z (isClosed_eq (by fun_prop) continuous_const) fun v=>?_
      change ⟪J v,u⟫=0
      rw [←adjoint_inner_right,l,inner_zero_right]
    exact n (inner_self_eq_zero.mp (t _))
  let U:=residual J S
  letI :CompleteSpace U:=(closed_residual J S).completeSpace_coe
  letI :Nontrivial U:=⟨⟨adjoint J u,dual_residual J S a w⟩,0,fun q=>m (congrArg Subtype.val q)⟩
  obtain ⟨r,t,y,b,c⟩:=attaining (restrict h U)
  have g:=equation t (y:=y) (by rw [b,one_pow,mul_one,c])
  let x:V:=y.val
  let z:=x-(r:ℂ) • adjoint J (J x)
  have v:z∈U:=U.sub_mem y.property (U.smul_mem _ (dual_residual J S a y.property))
  have j (f:V):⟪f,z⟫=⟪f,x⟫-(r:ℂ)*⟪J f,J x⟫:=by
    unfold z
    rw [inner_sub_right,inner_smul_right,adjoint_inner_right]
  have r0:z=0:=inner_self_eq_zero.mp ((j z).trans (sub_eq_zero.mpr (g ⟨z,v⟩)))
  refine ⟨J x,⟨x,rfl,r,t.1,fun f=>?_⟩,b,y.property⟩
  exact sub_eq_zero.mp ((j f).symm.trans (by rw [r0,inner_zero_right]))

end Resolution

end UV.RadialLight
