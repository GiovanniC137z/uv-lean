import UV.PhotonLimitReverse

/-! Momentum-local orthogonal projection. Unit axes stay explicit, and a real transverse vector is fixed by the projection. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell


open Submodule

def trans (u:Spatial):Spatial→L[ℝ] Spatial:=(ℝ ∙ u)ᗮ.starProjection
theorem trans_le (u v:Spatial):‖trans u v‖≤‖v‖:=
  ((trans u).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (ℝ ∙ u)ᗮ.starProjection_norm_le)
theorem trans_fixed {u v:Spatial} (q:⟪u,v⟫=0):trans u v=v:=
  starProjection_eq_self_iff.mpr (mem_orthogonal_singleton_iff_inner_right.mpr q)
theorem trans_perp (u v:Spatial):⟪u,trans u v⟫=0:=
  mem_orthogonal_singleton_iff_inner_right.mp (starProjection_apply_mem _ _)
theorem trans_formula (u v:Spatial):trans u v=v-(⟪u,v⟫/‖u‖^2) • u:=by
  rw [trans,starProjection_orthogonal_val,starProjection_singleton]
  rfl
theorem trans_neg (u:Spatial):trans (-u)=trans u:=by
  ext v
  rw [trans_formula,trans_formula,inner_neg_left,norm_neg,neg_div,neg_smul,smul_neg,neg_neg]
theorem trans_ct (v:Spatial) {u:Spatial} (h:u≠0):
    ContinuousAt (fun y=>trans y v) u:=by
  simp_rw [trans_formula]
  have a:‖u‖≠0:=norm_ne_zero_iff.mpr h
  fun_prop (disch:=positivity)
theorem rev_proj (R:ℝ) (k:Mode):projection R (rev k)=projection R k:=by
  change trans (p R (rev k))=trans _
  rw [rev_p,trans_neg]


end Cell
end UV.PhotonLimit
