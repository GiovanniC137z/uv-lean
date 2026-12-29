import UV.OpticalEndpointArbitraryProduct

/-! A disjoint union of the two index sets gives a common family for the reference and the marked operator. -/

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
variable {H I J:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (v u:I→H) (a c:J→H)
  (h:Summable (fun i=>‖v i‖*‖u i‖)) (k:Summable (fun i=>‖a i‖*‖c i‖))

omit [CompleteSpace H] [InnerProductSpace ℂ H] in
theorem union_summable (h:Summable (fun i=>‖v i‖*‖u i‖))
    (k:Summable (fun i=>‖a i‖*‖c i‖)) :
    Summable (fun i=>‖Sum.elim v a i‖*‖Sum.elim u c i‖) := by
  let f:=fun i=>‖Sum.elim v a i‖*‖Sum.elim u c i‖
  exact (HasSum.sum (f:=f) h.hasSum k.hasSum).summable

include h k in
theorem union_operator :
    nuclearOperator (Sum.elim v a) (Sum.elim u c)=nuclearOperator v u+nuclearOperator a c := by
  unfold nuclearOperator
  exact Summable.tsum_sum (f:=fun i=>nuclearRankOne (Sum.elim v a i) (Sum.elim u c i))
    (nuclear_operator_summable v u h) (nuclear_operator_summable a c k)

omit [CompleteSpace H] [InnerProductSpace ℂ H] in
theorem null_summable : Summable (fun i=>‖v i‖*‖(0:I→H) i‖):=by simp;exact summable_zero

omit [CompleteSpace H] in
theorem null_operator : nuclearOperator v 0=0 := by
  have t (i:I) : nuclearRankOne (v i) (0:H)=0 := by
    ext x : 1
    simp [nuclear_rank_one_apply]
  simp [nuclearOperator,t]

variable [DecidableEq I] [DecidableEq J]
include h k in
theorem add_perturbation (R:H→L[ℂ] H)
    (hR:Function.RightInverse R (fun x=>x-nuclearOperator v u x)) :
    schurNuclearDet (Sum.elim v a) (Sum.elim u c)=
      schurNuclearDet v u*schurNuclearDet a (fun i=>R (c i)) := by
  let X:=Sum.elim v a
  let x:=Sum.elim u (0:J→H)
  let y:=Sum.elim (0:I→H) c
  have s:Summable (fun i=>‖X i‖*‖x i‖):=union_summable _ _ _ _ h (null_summable a)
  have t:Summable (fun i=>‖X i‖*‖y i‖):=union_summable _ _ _ _ (null_summable v) k
  have e:nuclearOperator X x=nuclearOperator v u:=by
    rw [show X=Sum.elim v a from rfl,show x=Sum.elim u (0:J→H) from rfl,
      union_operator v u a 0 h (null_summable a),null_operator,add_zero]
  have f:nuclearOperator X (fun i=>R (y i))=nuclearOperator a (fun i=>R (c i)) := by
    have eq:(fun i=>R (y i))=Sum.elim (0:I→H) (fun i=>R (c i)) := by
      funext i;cases i <;> simp [y]
    rw [eq]
    unfold X
    rw [union_operator _ _ _ _ (null_summable v) (nuclear_map_summable R a c k),null_operator,zero_add]
  have u':Sum.elim u c=(fun i=>x i+y i) := by funext i;cases i <;> simp [x,y]
  rw [u',relative_product X x y s t R (by rw [e];exact hR),
    nuclear_det_congr_operator _ _ _ _ s h e,
    nuclear_det_congr_operator _ _ _ _ (nuclear_map_summable R X y t)
      (nuclear_map_summable R a c k) f]


end AllStrength

end UV.OpticalMoment
