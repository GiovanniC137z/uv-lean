import UV.PauliFierzFieldLimits
import UV.PauliFierzResolvent
import UV.PauliFierzSeparable
import UV.PauliFierzVariational

/-! Variational characterization of the inverse. Every strict lower bound has a finite-particle witness persisting under small changes of either boundary parameter. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

open Spectral ContinuousLinearMap

theorem velocity_cont (i:Fin 3) (z:D): Continuous (fun y:Slot=>B.velocity y e i z):=by
  obtain ⟨_,h,rfl⟩:=ket_surj z
  simp only [velocity,potential,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.add_apply]
  exact continuous_const.sub ((continuous_const (y:=e)).smul ((B.ann_cont i h).add (B.create_cont i h)))

theorem piece_cont (z:D) (i:Row):
    Continuous (fun y:Slot=>B.piece y e i z):=by
  rcases i with _|(_|i)
  · have c:Continuous (fun y:Slot=>B.shift y e):=
      continuous_const.add (continuous_const.mul cost_cont)
    exact c.sqrt.smul continuous_const
  · exact continuous_const
  · simp only [piece,LinearMap.smul_apply]
    exact (continuous_const (y:=√B.scale)).smul (B.velocity_cont e i z)

theorem embed_cont: Continuous embed:=
  (show Isometry embed from AddMonoidHomClass.isometry_of_norm _ embed_norm).continuous

theorem feature_cont (z:D):Continuous (fun y:Slot=>B.feature y e z):=by
  apply (PiLp.continuous_toLp 2 (fun _:Row=>Fock)).comp
    (continuous_pi fun i=>embed_cont.comp (B.piece_cont e z i))

def quad (v:Fock):=⟪v,B.R x e v⟫.re

theorem score_lt (u:Fock) (c:ℝ):
    c<B.quad x e u ↔ ∃ z:D,c<2*⟪u,embed z⟫.re-‖B.feature x e z‖^2:=by
  have k:=variational (X:=Fock) (Y:=↥(B.dom x e)) (B.incl x e) (B.R x e)
    (B.init x e) (B.init_dense x e) u c rfl
  simp_rw [incl_init] at k
  exact k

theorem quad_lsc (u:Fock):LowerSemicontinuous (fun y:Slot=>B.quad y e u):=by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro c
  have h:(fun y:Slot=>B.quad y e u) ⁻¹' Ioi c=
      ⋃ z:D,{y|c<2*⟪u,embed z⟫.re-‖B.feature y e z‖^2}:=by
    ext y
    rw [mem_iUnion];exact B.score_lt y e u c
  rw [h]
  exact isOpen_iUnion fun z=>isOpen_lt continuous_const
    (continuous_const.sub ((B.feature_cont e z).norm.pow 2))

end Charge

end UV.PauliFierz
