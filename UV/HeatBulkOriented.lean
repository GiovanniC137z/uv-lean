import UV.HeatBulkCovariant

/-! For every spin implementation the polarization, incoming momentum and marked chord all rotate together. The spin trace is unchanged. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks UV.RelativeSoft
open UV.FurtherCurvatureShell UV.ThermalTrace UV.MarkedRay
open scoped Matrix.Norms.L2Operator ContDiff Classical
namespace Soft
local notation "V" => OSFourSpace
variable {m a:ℝ} (hm:0<m) (ha:0<a)
variable {L:Motion} (S:SpinAction L)
variable {u v:ConeUnitDirection} (h:(lockedUnit v).val=L (lockedUnit u).val)

include S h
theorem rotate_contact (a:ℝ) {n:ℕ} (c:ℝ) (f:Fin (n+1)→ℝ) (p k:V):
    rotate S ((transferVertex u c f p).contact a k)=
      (transferVertex v c f (L p)).contact a (L k):=by
  unfold Vertex.contact contactAverage
  rw [← (rotate S).integral_comp_comm]
  apply integral_congr_ae
  filter_upwards with t
  simp only [transferVertex,mark,chordShift,rotate_derivative,h,map_add,map_sum,map_smul]

include hm in
theorem rotate_block (a:ℝ) {n:ℕ} (c:ℝ) (f:Fin (n+1)→ℝ) (p k:V):
    rotate S ((transferVertex u c f p).block m a k)=
      (transferVertex v c f (L p)).block m a (L k):=by
  rw [Vertex.block,Vertex.block,rotate_mul,rotate_contact S h,rotate_heat_leg hm S]
  simp only [transferVertex,map_add,map_smul]

omit S in
include hm in
theorem rotated (a:ℝ) (p k:V):
    thermalResponse m a v (L p) (L k)=thermalResponse m a u p k:=by
  obtain ⟨T⟩:=spin_action L
  unfold thermalResponse contactTerm bubbleTerm
  rw [←rotate_block hm T h,←rotate_block hm T h,←rotate_block hm T h,
    ←rotate_mul,rotate_trace,rotate_trace]

end Soft
end UV.HeatBulk
