import UV.PauliFierzKinetic

/-! The sum of squared norms in the manuscript, realized in a single Hilbert space of field and kinetic components. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

abbrev Row := Option (Option (Fin 3))
abbrev Values := PiLp 2 (fun _:Row=>Fock)

theorem radical (z:D):root_symbol.action.op (root_symbol.action.op z)=E_symbol.action.op z:=by
  obtain ⟨_,h,rfl⟩:=ket_surj z
  rw [DualAction.apply,DualAction.apply,DualAction.apply]
  apply Test.ket_eq
  funext w
  simp only [diag,←mul_assoc,←Complex.ofReal_mul,mul_self_sqrt (E_nn _)]

def piece : Row→EndD
  | none=>√(B.shift x e) • LinearMap.id
  | some none=>root_symbol.action.op
  | some (some i)=>√B.scale • B.velocity x e i

def feature : D →ₗ[ℂ] Values where
  toFun z:=WithLp.toLp 2 (fun i=>embed (B.piece x e i z))
  map_add':=by intro u z;apply PiLp.ext;intro i;change embed (B.piece x e i (u+z))=embed (B.piece x e i u)+embed (B.piece x e i z);rw [map_add,map_add]
  map_smul':=by
    intro c u
    apply PiLp.ext;intro i
    change embed (B.piece x e i (c • u))=c • embed (B.piece x e i u)
    rw [map_smul,map_smul]

theorem piece_ip (a:ℝ) (ha:0≤a) (z y:D) :
    ⟪√a • z,√a • y⟫=⟪z,a • y⟫:=by
  simp only [←Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,←mul_assoc,
    ←Complex.ofReal_mul,mul_self_sqrt ha]

theorem feature_ip (z y:D):
    ⟪B.feature x e z,B.feature x e y⟫=⟪embed z,embed (B.H x e y)⟫:=by
  rw [PiLp.inner_apply]
  change ∑ i, ⟪B.piece x e i z,B.piece x e i y⟫=⟪z,B.H x e y⟫
  rw [Fintype.sum_option,Fintype.sum_option,H_act]
  simp only [piece,LinearMap.smul_apply,LinearMap.id_apply,
    piece_ip _ (B.shift_pos x e).le,piece_ip _ B.scale_pos.le,
    root_symbol.adj,radical,inner_add_right,Finset.smul_sum,inner_sum]
  simp only [←Complex.coe_smul,inner_smul_right,B.velocity_symm,map_smul,add_assoc]

end Charge

end UV.PauliFierz
