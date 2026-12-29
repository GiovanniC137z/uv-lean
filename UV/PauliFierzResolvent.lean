import UV.PauliFierzClosure
import UV.PauliFierzInverse

/-! The Friedrichs inverse is a positive operator with dense range. Its graph is single-valued on the form domain and is its own adjoint. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

open ContinuousLinearMap

instance fock_nontrivial : Nontrivial Fock := by
  refine ⟨embed v,0,fun h=>?_⟩
  have l:=embed_norm v
  rw [h,norm_zero,v_norm] at l
  exact zero_ne_one l

theorem incl_injective : Function.Injective (B.incl x e):=by
  intro y w h
  apply ext_inner_right ℂ
  have t: (fun u:B.dom x e=>⟪y,u⟫)=(fun u=>⟪w,u⟫):=by
    refine (B.init_dense x e).equalizer (by fun_prop) (by fun_prop) ?_
    funext z
    simp only [Function.comp_apply,←B.adj_init x e z,adjoint_inner_right,h]
  exact congrFun t

abbrev Op := Fock →L[ℂ] Fock

def R : Op := Spectral.inverse (X:=Fock) (Y:=↥(B.dom x e)) (B.incl x e)
theorem R_bounds : (B.R x e).IsPositive ∧ ‖B.R x e‖≤(B.shift x e)⁻¹:=by
  apply Spectral.of_factor (X:=Fock) (Y:=↥(B.dom x e)) (B.incl x e) (B.R x e)
  · intro v';rfl
  · exact B.shift_pos x e
  · intro y
    exact ((B.incl x e).le_opNorm y).trans (mul_le_mul_of_nonneg_right (B.incl_norm x e) (norm_nonneg _))
theorem R_positive : (B.R x e).IsPositive:=(B.R_bounds x e).1
theorem R_sa : IsSelfAdjoint (B.R x e) := (B.R_positive x e).isSelfAdjoint

theorem R_norm : ‖B.R x e‖≤B.M⁻¹:=
  (B.R_bounds x e).2.trans ((inv_le_inv₀ (B.shift_pos x e) B.rest).mpr (B.shift_le x e))

theorem R_core (z:D):B.R x e (embed (B.H x e z))=embed z:=by
  change B.incl x e (adjoint (𝕜:=ℂ) (B.incl x e) (embed (B.H x e z)))=_
  rw [adj_init,incl_init]

theorem R_dense : DenseRange (B.R x e) := by
  intro y
  refine closure_mono ?_ (embed_dense y)
  rintro _ ⟨z,rfl⟩
  exact ⟨_,B.R_core x e z⟩

def graph (z w:Fock) : Prop := B.R x e w=z

theorem self_adjoint (z w:Fock) :
    (∀ u y,B.graph x e u y→⟪z,y⟫=⟪w,u⟫)↔ B.graph x e z w:=
  Spectral.self_adjoint (B.R_sa x e) z w

theorem R_inj : Function.Injective (B.R x e):=
  Spectral.injective (B.R_sa x e) (B.R_dense x e)

end Charge

end UV.PauliFierz
