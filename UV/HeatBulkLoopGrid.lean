import UV.HeatBulkJoint
import UV.HeatBulkGuard

/-! The physical reciprocal map includes the internal zero momentum in the massive loop. -/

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
open Volume.Lattice UV.OpticalMoment.Model.Tower

open Periodic Harmonics UV.ResumeCurvatureSmooth
theorem grid {R:ℝ} (hr:0<R) (k:TorusMode):
    (physical hr).mom k=Volume.Lattice.mark R k:=by
  ext i
  have h:=(physical hr).pair i (phaseVector k)
  change ⟪frame hr i,(physical hr).mom k⟫=2*π*phaseVector k i at h
  simp [frame,Module.Basis.unitsSMul_apply,Units.smul_def,
    real_inner_smul_left,EuclideanSpace.inner_single_left,phaseVector] at h
  apply mul_left_cancel₀ (by positivity:2*π*R≠0)
  rw [h]
  simp [Volume.Lattice.mark,Grid.point,Volume.Lattice.mesh]
  field_simp

theorem shell_snap {R:ℝ} (hr:1≤R) (k:V):
    shell (snap R k)≤15625*shell k:=by
  have w:‖k-snap R k‖≤4:=by
    apply (nearby (by linarith:0<R) k).trans
    rw [←mul_div_assoc,div_le_iff₀ (by linarith:0<R)];linarith
  rw [shell_id,shell_id]
  have l:=Grid.compare (by norm_num:0≤(6:ℝ)) w
  rw [show ((1:ℝ)+4)^(6:ℝ)=15625 by norm_num] at l
  exact l

theorem sum_grid {R:ℝ} (hr:0<R) (F:V→ℝ) (hi:Integrable (fun k=>F (snap R k))):
    HasSum (fun k:TorusMode=>(1/R)^4*F ((physical hr).mom k)) (∫ k,F (snap R k)):=by
  simp_rw [grid]
  simpa only [snap,Volume.Lattice.mark,Volume.Lattice.mesh,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    using Grid.accounted (positive hr) 0 F hi

end Soft
end UV.HeatBulk
