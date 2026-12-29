import UV.OpticalEndpointArbitraryAlgebra
import UV.OpticalEndpointArbitraryTail

/-! Multiplicativity in a shared nuclear expansion and the exact change of reference. No expansion of the unmarked hops in their strength occurs. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace AllStrength

open UV.ExpandedFredholm
variable {H I:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [DecidableEq I] (v u w:I→H)

variable [CompleteSpace H]
    (hu:Summable (fun i=>‖v i‖*‖u i‖)) (hw:Summable (fun i=>‖v i‖*‖w i‖))
include hu hw

theorem section_limit :
    schurNuclearDet v (fun i=>u i+(w i-nuclearOperator v u (w i)))=
      schurNuclearDet v u * schurNuclearDet v w := by
  let A:=nuclearOperator v u
  let U:=fun (s:Finset I) (i:I)=>u i+(w i-nuclearCut v u s (w i))
  let C:=‖A‖+1
  let d:=fun i=>‖v i‖*‖u i‖+(1+C)*(‖v i‖*‖w i‖)
  have hC:0≤C:=by unfold C;positivity
  have a:=nuclear_cut_tendsto v u hu
  have b:∀ᶠ s in atTop,‖nuclearCut v u s‖<C:=
    a.norm.eventually (gt_mem_nhds (lt_add_one _))
  have l (i:I) : Tendsto (fun s=>U s i) atTop (𝓝 (u i+(w i-A (w i)))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.sub
      ((ContinuousLinearMap.apply ℂ H (w i)).continuous.continuousAt.tendsto.comp a))
  have m:∀ᶠ s in atTop,∀ i,‖v i‖*‖U s i‖≤d i := by
    filter_upwards [b] with s hs
    intro i
    have k:‖nuclearCut v u s (w i)‖≤C*‖w i‖:=
      ((nuclearCut v u s).le_opNorm _).trans (mul_le_mul_of_nonneg_right hs.le (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add le_rfl ((norm_sub_le _ _).trans (add_le_add le_rfl k)))) (norm_nonneg _)).trans_eq ?_
    unfold d;ring
  have c:=diagonal_limit v _ U d (fun i=>by unfold d;positivity)
    (hu.add (hw.mul_left _)) l m
  apply tendsto_nhds_unique c
  exact ((nuclear_section_tendsto v u hu).mul (nuclear_section_tendsto v w hw)).congr
    fun s=>by rw [←Matrix.det_mul,section_product]

theorem relative_product (R:H→L[ℂ] H)
    (hR:Function.RightInverse R (fun x=>x-nuclearOperator v u x)) :
    schurNuclearDet v (fun i=>u i+w i)=
      schurNuclearDet v u * schurNuclearDet v (fun i=>R (w i)) := by
  rw [←section_limit v u _ hu (nuclear_map_summable R v w hw)]
  simp_rw [show ∀ i,R (w i)-nuclearOperator v u (R (w i))=w i from fun i=>hR (w i)]


end AllStrength

end UV.OpticalMoment
