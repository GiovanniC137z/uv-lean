import UV.ContinueOrderedHopPlacementAlgebra

/-! The increments of the canonical closed position path agree with the charged Fourier closure variables. -/

noncomputable section
open MeasureTheory Finset Set
open scoped RealInnerProductSpace

namespace UV.SectorPlane.OrderedTwoBandPath

/-- The actual signed increment at a labelled hop of a closed path. -/
def hopVector (P : OrderedTwoBandPath) (j : Fin P.hops) : OrderedHopStep := (P.duration j,P.step j)

theorem return_hopVector {n : ℕ} (d : Fin n → OrderedHopStep) (j : Fin (n+1)) :
    (returnPath d).hopVector j = orderedHopStepAt d j := by
  let v := fun k : ℕ => if h : k<n+1 then orderedHopStepAt d ⟨k,h⟩ else 0
  change (((∑ i ∈ range (j.val+1),v i).1-(∑ i ∈ range j.val,v i).1),
    ((∑ i ∈ range (j.val+1),v i).2-(∑ i ∈ range j.val,v i).2)) = _
  rw [sum_range_succ]
  simp [v,j.isLt]

end UV.SectorPlane.OrderedTwoBandPath
