import UV.OpticalEndpointArbitraryAnalytic

/-! One common finite row space for the unperturbed determinant and the insertion. The cross term is required before passing to the Fredholm limit. -/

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

theorem section_product (s:Finset I) :
    nuclearSectionMatrix v u s*nuclearSectionMatrix v w s =
      nuclearSectionMatrix v (fun i=>u i+(w i-nuclearCut v u s (w i))) s := by
  let A:Matrix s s ℂ:=fun i j=>⟪v i,u j⟫
  let B:Matrix s s ℂ:=fun i j=>⟪v i,w j⟫
  let C:Matrix s s ℂ:=fun i j=>⟪v i,nuclearCut v u s (w j)⟫
  have h:A*B=C:=by
    ext i j
    simp only [A,B,C,Matrix.mul_apply,nuclear_cut_apply,inner_sum,inner_smul_right]
    rw [←Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun k _=>mul_comm _ _
  change (1-A)*(1-B)=_
  rw [sub_mul,one_mul,mul_sub,mul_one,h]
  ext i j
  simp only [Matrix.sub_apply,nuclearSectionMatrix,Matrix.of_apply,inner_add_right,inner_sub_right,A,B,C]
  ring

omit [DecidableEq I] in
theorem vector_change [CompleteSpace H]
    (hu:Summable (fun i=>‖v i‖*‖u i‖)) (hw:Summable (fun i=>‖v i‖*‖w i‖)) :
    nuclearOperator v (fun i=>u i+w i)=nuclearOperator v u+nuclearOperator v w := by
  unfold nuclearOperator
  rw [←(nuclear_operator_summable v u hu).tsum_add (nuclear_operator_summable v w hw)]
  apply tsum_congr;intro i
  ext x : 1
  simp only [ContinuousLinearMap.add_apply,nuclear_rank_one_apply,smul_add]


end AllStrength

end UV.OpticalMoment
