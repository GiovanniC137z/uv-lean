import UV.OpticalEndpointOrderedEdge

/-! Reversal of a loop permutes space and time separately. The product law is unchanged for any finite box and any slab interval. The permutation is that of ContinueTwoBandSlabReversal. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace SlabOrder

abbrev Idx (n : ℕ) := Fin (2*n+2)
def revTime {n : ℕ} (i : Idx n) := i.rev+1
theorem rev_next {n : ℕ} (i : Idx n) : (i+1).rev+1 = i.rev := by
  apply Fin.ext
  have hb := i.isLt
  simp only [Fin.val_add,Fin.val_rev,Fin.val_one]
  by_cases h : i.val+1 < 2*n+2
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
    omega
  · have he : i.val+1=2*n+2 := by omega
    rw [he,Nat.mod_self]
    simp only [zero_add]
    rw [show 2*n+2-1+1=2*n+2 by omega, Nat.mod_self]; omega

theorem rev_slot {n : ℕ} (i : Idx n) :
    decide (i.val%2=0) = !(decide (i.rev.val%2=0)) := by
  have hi := i.isLt
  simp only [Fin.val_rev]
  by_cases h : i.val%2=0
  all_goals simp [h]; omega

def reindex {I X : Type*} [MeasurableSpace X] (e : Equiv.Perm I) :
    (I → X) ≃ᵐ (I → X) := MeasurableEquiv.arrowCongr' e.symm (MeasurableEquiv.refl X)

theorem reindex_preserving {I X : Type*} [Fintype I] [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (e : Equiv.Perm I) :
    MeasurePreserving (reindex (X:=X) e) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) :=
  measurePreserving_arrowCongr' _ _ _ _ fun _ => MeasurePreserving.id μ

def revEquiv (n : ℕ) : (Idx n → TwoBandPoint) ≃ᵐ (Idx n → TwoBandPoint) :=
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℝ Spatial (Idx n)
  let f := reindex (X:=ℝ) (Fin.revPerm.trans (Equiv.addRight (1 : Idx n)))
  let s := reindex (X:=Spatial) (Fin.revPerm : Equiv.Perm (Idx n))
  E.trans ((f.prodCongr s).trans E.symm)

theorem reversal_measure (n:ℕ) (t:Measure ℝ) (x:Measure Spatial) [SigmaFinite t] [SigmaFinite x] :
    let μ:=Measure.pi (fun _:Idx n=>t.prod x)
    MeasurePreserving (revEquiv n) μ μ := by
  let E:=MeasurableEquiv.arrowProdEquivProdArrow ℝ Spatial (Idx n)
  have h:=measurePreserving_arrowProdEquivProdArrow ℝ Spatial (Idx n) (fun _=>t) (fun _=>x)
  exact (h.symm E).comp (((reindex_preserving t _).prod (reindex_preserving x _)).comp h)

end SlabOrder

end UV.OpticalMoment
