import UV.HeatBulkLineLimit
import UV.HeatBulkLoopGrid
import UV.ZeroKuboPrepare

/-! The plane-wave expansion uses the same real normalization and sign convention as the finite photon field. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open Matrix UV.CellSpectrum UV.RelativeSoft UV.HeatLinkMarks UV.HeatLinkMarks.ElectricOrders
open UV.WilsonCharge UV.FurtherCurvatureShell UV.SectorPlane UV.NextCurvatureLaw
open UV.ThermalTrace
open scoped Matrix.Norms.L2Operator Classical
namespace Soft.Line
local notation "V" => OSFourSpace
open Periodic Harmonics UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m)
variable (k:MeanZeroMode) (u:ConeUnitDirection)

def component (k:MeanZeroMode):Bool:=decide (¬0<k.val (firstActive k))
def source (hr:0<R) (k:MeanZeroMode) (u:ConeUnitDirection):Ray (physical hr):=⟨k,lockedUnit u⟩
def pure (hr:0<R) (k:MeanZeroMode) (u:ConeUnitDirection):Connection (frame hr):=
  waves hr (fun _:Unit=>k) (fun _=>(lockedUnit u).val)

theorem pure_at (x:V):(pure hr k u).A x=shape R k x • (lockedUnit u).val:=by
  simp [pure,waves,wave]

theorem signed (i:Bool):
    ((beams (source hr k u) i):V)=if i then Harmonics.momentum R k else -Harmonics.momentum R k:=by
  have b:((beams (source hr k u) true):V)=Harmonics.momentum R k:=
    (momentum_value (physical hr) k.val).trans ((grid hr k.val).trans (Volume.Lattice.mark_mode R k))
  cases i
  · rw [show false=opposite true from rfl,beams_opposite,Submodule.coe_neg,b]
    rfl
  exact b

theorem plane : PlaneField (pure hr k u).toField (fun _=>lockedUnit u)
    (beams (source hr k u)) (weights (component k)):=by
  intro x z
  rw [pure_at,real_inner_smul_right,Fintype.sum_bool]
  simp only [HeatLinkMarks.phase,signed,Bool.false_eq_true,if_false,if_true,inner_neg_right,
    Harmonics.momentum,shape_read,phaseLinear,innerSL_apply,real_inner_smul_right,real_inner_comm x (phaseVector k)]
  by_cases h:0<k.val (firstActive k) <;>
    simp only [component,h,weights,not_true_eq_false,not_false_eq_true,decide_false,decide_true,Bool.false_eq_true,if_false,if_true,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_sin,Complex.sin,Complex.ofReal_cos,Complex.cos] <;> ring

end Soft.Line
end UV.HeatBulk
