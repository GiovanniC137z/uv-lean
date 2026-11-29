import UV.ContinueOrderedCurrentReturn

/-! Public based vertices and signed displacements in the native cyclic
order, with the dependent closing step first. -/

noncomputable section

open Finset

namespace UV.SectorPlane.OrderedTwoBandPath

variable {n : ℕ}

def returnDisplacement (d : Fin n → OrderedHopStep) (j : ℕ) : OrderedHopStep :=
  if h : j<n+1 then (Fin.cons (orderedHopClosingStep d) d : Fin (n+1) → OrderedHopStep) ⟨j,h⟩ else 0

theorem return_vertex_prefix (d : Fin n → OrderedHopStep) (j : ℕ) :
    ((returnPath d).time j, (returnPath d).position j) = ∑ k ∈ range j, returnDisplacement d k := rfl

theorem return_vertex_origin (d : Fin n → OrderedHopStep) : ((returnPath d).time 0,(returnPath d).position 0) = 0 := by
  simp only [return_vertex_prefix,range_zero,sum_empty]

theorem return_vertex_succ (d : Fin n → OrderedHopStep) (j : Fin (n+1)) :
    ((returnPath d).time (j.val+1),(returnPath d).position (j.val+1)) =
      ((returnPath d).time j,(returnPath d).position j) + (Fin.cons (orderedHopClosingStep d) d : Fin (n+1) → OrderedHopStep) j := by
  simp only [return_vertex_prefix,sum_range_succ,returnDisplacement,dif_pos j.isLt,Fin.eta]

end UV.SectorPlane.OrderedTwoBandPath
