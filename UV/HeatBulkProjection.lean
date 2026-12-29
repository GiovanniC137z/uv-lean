import UV.HeatBulkSuppression

/-! The dimensionless tensor sees only the transverse projection. This varies continuously away from zero even along changing lattice directions. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume


open scoped Classical
def plane (p:V):V→L[ℝ] V:=(ℝ ∙ p)ᗮ.starProjection
theorem plane_at (p v:V):plane p v=v-(⟪p,v⟫/‖p‖^2) • p:=by
  rw [plane,Submodule.starProjection_orthogonal_val,Submodule.starProjection_singleton]
  rfl
theorem plane_fix {p v:V} (h:⟪p,v⟫=0):plane p v=v:=by simp [plane_at,h]
theorem plane_mode {R:ℝ} (hr:0<R) (k:MeanZeroMode):plane (momentum R k)=transverse k:=by
  unfold plane momentum transverse
  congr 1
  rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hr.ne'))]
theorem plane_ct {p:V} (z:p≠0) (v:V):ContinuousAt (fun q=>plane q v) p:=by
  simp only [plane_at]
  have h:‖p‖^2≠0:=pow_ne_zero _ (norm_ne_zero_iff.mpr z)
  fun_prop (disch:=exact h)
theorem plane_orth (p v:V):⟪p,plane p v⟫=0:=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (Submodule.starProjection_apply_mem _ _)

end Volume
end UV.HeatBulk
