import UV.HeatLinkPhaseLower
import UV.HeatLinkChiralCost

/-! Translation of the full period cell and exact unfolding over all winding lifts. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
local notation "V" => OSFourSpace
variable (b:NormalReciprocalBasis)

theorem unfold_lifts (g:V→ℝ≥0∞) (hg:Measurable g) (x:V):
    (∫⁻ y,∑' k : NormalReciprocalLattice b, g ((k:V)+(y-x)) ∂cellVolume b) = ∫⁻ z,g z:=by
  let L:=NormalReciprocalLattice b
  letI : MeasurableVAdd L V := inferInstanceAs (MeasurableVAdd (NormalReciprocalLattice b).toAddSubgroup V)
  letI : VAddInvariantMeasure L V volume := inferInstanceAs (VAddInvariantMeasure (NormalReciprocalLattice b).toAddSubgroup V volume)
  simp_rw [sub_eq_add_neg,←add_assoc]
  rw [lintegral_tsum (f:=fun (k:L) (z:V)=>g (((k:V)+z)+ -x))
    (fun k=>(hg.comp ((measurable_const.add measurable_id).add_const (-x))).aemeasurable)]
  exact ((ZSpan.isAddFundamentalDomain b volume).lintegral_eq_tsum'' (fun z=>g (z+ -x))).symm.trans
    (lintegral_add_right_eq_self _ (-x))

theorem cell_period (g:V→ℝ≥0∞) (hg:Measurable g)
    (hp:∀ (k:NormalReciprocalLattice b) z,g ((k:V)+z)=g z) (x:V):
    (∫⁻ y,g (y-x) ∂cellVolume b) = ∫⁻ z,g z ∂cellVolume b:=by
  classical
  let S:=ZSpan.fundamentalDomain b
  have hS:MeasurableSet S:=ZSpan.fundamentalDomain_measurableSet b
  have u (z:V): g z=∑' k : NormalReciprocalLattice b, S.indicator g ((k:V)+z):=by
    obtain ⟨k,hk,hu⟩:=ZSpan.exist_unique_vadd_mem_fundamentalDomain b z
    rw [tsum_eq_single k,indicator_of_mem (show (k:V)+z∈S from hk),hp]
    intro l hl
    exact indicator_of_notMem (fun h=>hl (hu l h)) _
  simp_rw [fun y=>u (y-x)]
  rw [unfold_lifts b _ (hg.indicator hS),lintegral_indicator hS]
  rfl


end UV.CriticalWilson
