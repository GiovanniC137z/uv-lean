import UV.HeatBulkLineLog
import UV.HeatBulkWire

/-! An exact transverse displacement in one Fourier slot creates the normalized real wave of the Hessian calculation. -/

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

variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)
open Soft
open scoped Classical
variable (k:MeanZeroMode) (u:ConeUnitDirection)

include hr in
theorem projection_ok (v:V) (h:⟪momentum R k,v⟫=0):transverse k v=v:=by
  rw [transverse,Submodule.starProjection_eq_self_iff,Submodule.mem_orthogonal_singleton_iff_inner_right]
  rw [momentum,real_inner_smul_left] at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hr.ne')

theorem mask_image :(mask k).image Prod.fst={k}:=by
  ext i
  simp [mask,Finset.image_image,Function.comp_def,leg,eq_comm]

theorem emit (h:⟪momentum R k,(lockedUnit u).val⟫=0) (x:V):
    (fixed hr a (mask k) (data (lockedUnit u).val)).A x=
      amp hr a k • (Line.pure hr k u).A x:=by
  have f:feature (mask k) (data (lockedUnit u).val) k=(lockedUnit u).val:=by
    ext i
    simp [feature,data,mem_mask]
  rw [fixed,mask_image,series_at,Finset.sum_singleton,f,loadMode,projection_ok hr k _ h,Line.pure_at,
    smul_comm]
  rfl

def gain (m a R:ℝ) (u:ConeUnitDirection) (p:V):=
  Lattice.weight a p*(1/2*fromGrid m a R u p+1/2*fromGrid m a R u (-p))

include hR hm in
theorem exact_gain (h:⟪momentum R k,(lockedUnit u).val⟫=0):
    jacobi (m:=m) hr ha (mask k) (data (lockedUnit u).val)=gain m a R u (momentum R k):=by
  rw [jacobi,rescaled ha (period_gap hr hR) _ (emit hr k u h),Line.pure_log hr hR ha hm,
    Lattice.tag_cost hr,Fintype.sum_bool]
  simp only [Line.signed,Bool.false_eq_true,if_false,if_true]
  rw [gain,←Line.loop hr hR ha hm u,←Line.loop hr hR ha hm u]
  ring

end Volume
end UV.HeatBulk
