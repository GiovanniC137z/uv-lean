import UV.PauliFierzDomain
import UV.PauliFierzAdjoint

/-! A symmetric-domain pairing gives the full descended linear map without a choice of representative in its action laws. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

structure DualAction (F:Wave→Wave) : Prop where
  act:∀ {f},Test f→Test (F f)
  dual:∀ {g} (l:Test g),∃ z:D, ∀ {f} (h:Test f),⟪(act h).ket,l.ket⟫=⟪h.ket,z⟫

namespace DualAction
variable {F:Wave→Wave} (A:DualAction F)
def onD (x:D):D:=(A.act (ket_surj x).choose_spec.choose).ket

theorem pair {g:Wave} (l:Test g):∃ z:D,∀ x,⟪A.onD x,l.ket⟫=⟪x,z⟫:=by
  obtain ⟨z,a⟩:=A.dual l
  exact ⟨z,fun x=>(a (ket_surj x).choose_spec.choose).trans
    (congrArg (fun v:D=>⟪v,z⟫) (ket_surj x).choose_spec.choose_spec)⟩

def op : D →ₗ[ℂ] D where
  toFun:=A.onD
  map_add':=by
    intro x y
    apply ket_ext
    intro g l
    obtain ⟨z,b⟩:=A.pair l
    rw [inner_add_left,b,b,b,inner_add_left]
  map_smul':=by
    intro c x
    apply ket_ext
    intro g l
    obtain ⟨z,b⟩:=A.pair l
    rw [RingHom.id_apply,inner_smul_left,b,b,inner_smul_left]

theorem apply {f:Wave} (h:Test f):A.op h.ket=(A.act h).ket:=by
  apply ket_ext
  intro g l
  obtain ⟨z,t⟩:=A.dual l
  exact (t (ket_surj h.ket).choose_spec.choose).trans
    ((congrArg (fun v:D=>⟪v,z⟫) (ket_surj h.ket).choose_spec.choose_spec).trans (t h).symm)
end DualAction

variable {u:Mode→ℝ}

def Smear.up (p:Smear u) : DualAction (create u) :=
  ⟨fun h=>h.create p,fun l=>⟨(l.ann p).ket,fun h=>creation_adjoint p h l⟩⟩
def Smear.down (p:Smear u) : DualAction (ann u) :=
  ⟨fun h=>h.ann p,fun l=>⟨(l.create p).ket,fun h=>by
    rw [←inner_conj_symm,←inner_conj_symm (𝕜:=ℂ) h.ket]
    exact congrArg (conj:ℂ→ℂ) (creation_adjoint p l h).symm⟩⟩

theorem Smear.adj (p:Smear u) (x y:D) :
    ⟪p.up.op x,y⟫=⟪x,p.down.op y⟫ := by
  obtain ⟨_,h,rfl⟩:=ket_surj x
  obtain ⟨_,l,rfl⟩:=ket_surj y
  rw [p.up.apply,p.down.apply]
  exact creation_adjoint p h l

end UV.PauliFierz
