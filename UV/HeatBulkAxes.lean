import UV.HeatBulkOriented

/-! Two reflections carry any unit transverse test and its external momentum to the reference plane. Only the continuum Hessian undergoes this change of variables. -/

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

theorem transport {x y:V} (hx:‖x‖=‖y‖) (u v:UnitVector V)
    (a:⟪x,u.val⟫=0) (b:⟪y,v.val⟫=0):
    ∃ L:Motion,L x=y ∧ L u.val=v.val:=by
  let A:Motion:=(ℝ ∙ (x-y))ᗮ.reflection
  have r:A x=y:=Submodule.reflection_sub hx
  have e:⟪y,A u.val⟫=0:=by rw [←r,A.inner_map_map,a]
  let B:Motion:=(ℝ ∙ (A u.val-v.val))ᗮ.reflection
  have t:B y=y:=by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,e,b,sub_self]
  have z:B (A u.val)=v.val:=Submodule.reflection_sub (by rw [A.norm_map,u.property,v.property])
  exact ⟨A.trans B,by rw [LinearIsometryEquiv.trans_apply,r,t],z⟩

local instance : MeasurableSpace EuclideanPlaneMomentum:=borel _
local instance : BorelSpace EuclideanPlaneMomentum:=⟨rfl⟩
include hm ha in
theorem reduction {p:V} (u:ConeUnitDirection) (t:⟪p,(lockedUnit u).val⟫=0):
    (∫ k,thermalResponse m a u p k)= -4*∫ k,heatWidthNativeResponse m a k ‖p‖:=by
  have d:‖p‖=‖heatSectorCoordinates (softRayMomentum ‖p‖)‖:=by
    rw [heatSectorCoordinates.norm_map,softRayMomentum_norm,abs_norm]
  have q:⟪heatSectorCoordinates (softRayMomentum ‖p‖),(lockedUnit softTransverse).val⟫=0:=by
    rw [lockedUnit,heatSectorCoordinates.inner_map_map,softRayMomentum_transverse]
  obtain ⟨L,s,h⟩:=transport d _ _ t q
  rw [←thermal_integral hm ha ‖p‖]
  change _=∫ k,thermalResponse m a softTransverse (heatSectorCoordinates (softRayMomentum ‖p‖)) k
  rw [←L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
    (thermalResponse m a softTransverse (heatSectorCoordinates (softRayMomentum ‖p‖)))]
  exact integral_congr_ae (ae_of_all _ fun k=>by rw [←s];exact (rotated hm h.symm a p k).symm)

end Soft
end UV.HeatBulk
