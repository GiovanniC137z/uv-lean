import UV.HeatLinkPolygonLength

/-! The manuscript constant 1 + (2π)⁻¹ holds uniformly over all lifted polygons on the same physical cell, including noncontractible loops. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Polygon

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.ExtendCurvaturePotential UV.NextCurvatureLaw UV.CellSpectrum Periodic
open UV.CriticalWilson.Modes
variable {R : ℝ} {D : ChordFrame}
variable (hr : 0 < R)
local notation "μR" => HeatLinkMarks.cellVolume (frame hr)
open UV.RelativeSoft.Chord
variable {n : ℕ} (B : Connection (frame hr)) (z : Fin n → V)

variable (w : Net (frame hr)) (cl : ∑ i,z i = (w:V))
include cl

theorem winding_cost : ‖(w:V)‖ * R ≤ (2*π)⁻¹ * length z ^ 2 := by
  by_cases e : w=0
  · rw [e,Submodule.coe_zero,norm_zero,zero_mul]
    positivity
  have d : ‖(w:V)‖ ≤ length z := by rw [←cl]; exact norm_sum_le _ z
  rw [←div_eq_inv_mul,le_div_iff₀ (by positivity)]
  apply le_trans _ (pow_le_pow_left₀ (norm_nonneg _) d 2)
  simpa only [pow_two,mul_assoc,mul_comm R] using
    mul_le_mul_of_nonneg_left (winding_gap hr w e) (norm_nonneg (w:V))

theorem lifted_bound {U : ℝ} (h : Controlled B U) :
    Size μR (J hr B z) ((1+(2*π)⁻¹) * length z ^ 2 * √U) := by
  rw [split_current hr B z cl]
  obtain ⟨p,q⟩ := (remainder_size hr B z h).add (base_size hr B h (w:V))
  refine ⟨p,q.trans ?_⟩
  rw [add_mul,one_mul,add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (winding_cost hr z w cl) (sqrt_nonneg _))

theorem winding (mean : ∀ i : Fin 4,(∫ x,B.A x i ∂μR) = 0) :
    MemLp (J hr B z) 2 μR ∧
      √(∫ x,J hr B z x ^2 ∂μR) ≤ (1+(2*π)⁻¹) * length z ^ 2 * √(gradientSquare hr B) := by
  have p := lifted_bound hr B z w cl (controlled hr B mean)
  exact ⟨p.choose,p.bound⟩


end UV.SlabPhoton.Polygon
