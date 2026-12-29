import UV.HeatBulkSelect

/-! Translation by a physical quarter period interchanges the two real quadratures. The resulting symmetric frequency block is even. -/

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
namespace Action
variable (A:Action)
variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)
variable (k l:MeanZeroMode) (v w:V)
local notation "X" => readingMode hr hR ha m e


theorem turn_inner (R:ℝ) (k:MeanZeroMode) (x:V):turn R x k=⟪momentum R k,x⟫:=by
  rw [turn,phaseLinear,innerSL_apply,momentum,real_inner_smul_left,real_inner_smul_right]

include hr in
theorem mom_ne (k:MeanZeroMode):momentum R k≠0:=
  norm_pos_iff.mp ((one_div_pos.mpr hr).trans_le (momentum_gap hr k))

include hr in
theorem quarter:∃ d,turn R d k=π/2:=by
  have h:=norm_pos_iff.mpr (mom_ne hr k)
  refine ⟨(π/2/‖momentum R k‖^2) • momentum R k,?_⟩
  rw [turn_inner,real_inner_smul_right,real_inner_self_eq_norm_sq]
  exact div_mul_cancel₀ _ (by positivity)

theorem even :
    ⟪X (mate k) v,X (mate k) w⟫=⟪X k v,X k w⟫:=by
  obtain ⟨d,h⟩:=quarter hr k
  have s:=(slide R d).pair (m:=m) hr hR ha e k k v w (slides hr hR ha e d)
  simpa only [slide,h,Real.cos_pi_div_two,Real.sin_pi_div_two,zero_smul,one_smul,zero_add] using s

end Action
end Volume
end UV.HeatBulk
