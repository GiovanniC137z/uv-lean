import UV.PauliFierzCharge

/-! The kinetic square on the complex invariant domain. All three components are symmetric even when the spatial momenta do not commute with the fields. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

abbrev EndD:=D →ₗ[ℂ] D

def drift (i:Fin 3):EndD := B.P i • LinearMap.id - (k_symbol i).action.op
def potential (i:Fin 3):EndD := (B.smear x i).down.op + (B.smear x i).up.op
def velocity (i:Fin 3):EndD := B.drift i - e • B.potential x i

theorem velocity_act (i:Fin 3) (z:D) :
    B.velocity x e i z =
    UV.MobilePhoton.kinetic (B.core x) (B.P i) e i z :=rfl

theorem drift_symm (i:Fin 3) (z y:D) :
    ⟪B.drift i z,y⟫=⟪z,B.drift i y⟫:=by
  change ⟪B.P i • z - (k_symbol i).action.op z,y⟫=⟪z,B.P i • y-(k_symbol i).action.op y⟫
  rw [inner_sub_left,inner_sub_right,(k_symbol i).adj,←Complex.coe_smul,←Complex.coe_smul,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal]

theorem potential_symm (i:Fin 3) (z y:D) :
    ⟪B.potential x i z,y⟫=⟪z,B.potential x i y⟫:=by
  obtain ⟨_,l,rfl⟩:=ket_surj z
  obtain ⟨_,h,rfl⟩:=ket_surj y
  simp only [potential,LinearMap.add_apply,DualAction.apply,←Test.ket_add]
  exact field_symm (B.smear x i) l h

theorem velocity_symm (i:Fin 3) (z y:D) :
    ⟪B.velocity x e i z,y⟫=⟪z,B.velocity x e i y⟫:=by
  simp only [velocity,LinearMap.sub_apply,LinearMap.smul_apply,inner_sub_left,
    inner_sub_right,←Complex.coe_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,B.drift_symm,B.potential_symm]

def shift : ℝ := B.M + e^2 * vacuumCost x.1 x.2
def scale := 1/(2*B.m)
theorem shift_le : B.M ≤ B.shift x e :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (vacuumCost_nn ..))
theorem shift_pos : 0 < B.shift x e := B.rest.trans_le (B.shift_le x e)
theorem scale_pos : 0 < B.scale := by unfold scale;have:=B.mass;positivity

def H : EndD := B.shift x e • LinearMap.id + E_symbol.action.op +
  B.scale • (∑ i,(B.velocity x e i).comp (B.velocity x e i))

theorem H_act (z:D): B.H x e z = B.shift x e • z + E_symbol.action.op z +
    B.scale • (∑ i,B.velocity x e i (B.velocity x e i z)):=by
  simp only [H,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
    LinearMap.sum_apply,LinearMap.comp_apply]

theorem H_vac : B.H x e v = UV.MobilePhoton.onVacuum (B.core x) B.P e B.m B.M
    (vacuumCost x.1 x.2):=by
  rw [H_act,E_symbol.kills rfl,add_zero]
  rfl

end Charge

end UV.PauliFierz
