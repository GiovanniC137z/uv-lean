import UV.OpticalEndpointOrderedReverse

/-! The index reversal of the alternating polygon preserves the measure also for a spatial base with a finite spin fibre. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace AllStrength

open SlabOrder

variable {X:Type} [MeasurableSpace X]

def reflectPath (n : ℕ) : (Idx n → (ℝ × X)) ≃ᵐ (Idx n → (ℝ × X)) :=
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℝ X (Idx n)
  let f := reindex (X:=ℝ) (Fin.revPerm.trans (Equiv.addRight (1 : Idx n)))
  let s := reindex (X:=X) (Fin.revPerm : Equiv.Perm (Idx n))
  E.trans ((f.prodCongr s).trans E.symm)

theorem reflect_measure (n:ℕ) (t:Measure ℝ) (x:Measure X) [SigmaFinite t] [SigmaFinite x] :
    let μ:=Measure.pi (fun _:Idx n=>t.prod x)
    MeasurePreserving (reflectPath n) μ μ := by
  let E:=MeasurableEquiv.arrowProdEquivProdArrow ℝ X (Idx n)
  have h:=measurePreserving_arrowProdEquivProdArrow ℝ X (Idx n) (fun _=>t) (fun _=>x)
  exact (h.symm E).comp (((reindex_preserving t _).prod (reindex_preserving x _)).comp h)



end AllStrength

end UV.OpticalMoment
