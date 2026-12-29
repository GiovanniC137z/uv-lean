import UV.PauliFierzRest
import UV.PauliFierzSoft

/-! The mass, rest energy and conserved total momentum belong to the particle. The squared width and the boundary distance are independent positive coordinates until a measurable width law is specified. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane

abbrev Depth := Ioi (0:ℝ)
abbrev Slot := Depth × Depth

structure Charge where
  d:Frame
  P:Spatial
  m:ℝ
  M:ℝ
  mass:0<m
  rest:0<M

variable (B:Charge) (x:Slot)

def Charge.g (i:Fin 3) := vector B.d x.1 x.2 i
theorem Charge.smear (i:Fin 3) : Smear (B.g x i):=
  physical_smear B.d x.1.property x.2.property.le i

theorem Charge.commutation (i j:Fin 3) (z:D) :
    (B.smear x i).down.op ((B.smear x j).up.op z)=
    (B.smear x j).up.op ((B.smear x i).down.op z) +
    (if i=j then gamma x.1 x.2 else 0) • z := by
  obtain ⟨_,h,rfl⟩:=ket_surj z
  rw [DualAction.apply,DualAction.apply,DualAction.apply,DualAction.apply,←Test.ket_real,
    ←Test.ket_add]
  apply Test.ket_eq
  rw [contraction (B.smear x i) (B.smear x j) h,Charge.g,Charge.g,
    gram_vector B.d x.1.property x.2.property.le]

scoped instance realParticles : InnerProductSpace ℝ D := InnerProductSpace.rclikeToReal ℂ D

def Charge.core : UV.MobilePhoton.Core D where
  v:=v
  a i:= (B.smear x i).down.op.restrictScalars ℝ
  c i:= (B.smear x i).up.op.restrictScalars ℝ
  K i:= (k_symbol i).action.op.restrictScalars ℝ
  γ:=gamma x.1 x.2
  unit:=by
    rw [real_inner_eq_re_inner ℂ,v_unit];rfl
  annihilate i:=(B.smear x i).kills
  rest i:=(k_symbol i).kills rfl
  adj i z y:=by
    rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ]
    exact congrArg Complex.re ((B.smear x i).adj z y)
  ccr i j z:=B.commutation x i j z
  transverse:=transverse_vac B.d x.1.property x.2.property.le

theorem Charge.norm_P : (∑ i,B.P i ^2)=‖B.P‖^2:=by
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]

end UV.PauliFierz
