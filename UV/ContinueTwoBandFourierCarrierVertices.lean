import UV.ContinueOrderedHopSlab
import UV.ContinueOrderedCurrentReturnCoordinates

/-! The time coordinates in the actual slab vertices have unit Jacobian
in the independent signed carrier durations. The dependent closing
duration is the first edge in the manuscript's return path. -/

noncomputable section
open MeasureTheory Set

namespace UV.SectorPlane

def twoBandCarrierVertices : (n : ℕ) → ℝ → (Fin n → ℝ) → Fin n → ℝ
  | 0, _, u => u
  | n+1, t, u => Fin.cons (t-∑ j,u j) (twoBandCarrierVertices n t (fun j => u j.succ))

private theorem carrier_zero {n : ℕ} (t : ℝ) (u : Fin (n+1) → ℝ) :
    twoBandCarrierVertices _ t u 0 = t-∑ j,u j := rfl

private theorem carrier_succ {n : ℕ} (t : ℝ) (u : Fin (n+1) → ℝ) (j : Fin n) :
    twoBandCarrierVertices _ t u j.succ = twoBandCarrierVertices n t (fun i => u i.succ) j := rfl

private theorem carrier_adjacent {n : ℕ} (t : ℝ) (u : Fin (n+1) → ℝ) (j : Fin n) :
    twoBandCarrierVertices _ t u j.succ = twoBandCarrierVertices _ t u j.castSucc + u j.castSucc := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [carrier_succ,carrier_zero,Fin.castSucc_zero,Fin.sum_univ_succ]; ring
    · exact ih (fun k => u k.succ) i

theorem twoBand_carrier_vertices_preserving (n : ℕ) (t : ℝ) :
    MeasurePreserving (twoBandCarrierVertices n t) volume volume := by
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih =>
    have h := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have swap₁ := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Fin n → ℝ))))
    have swap₂ := (Measure.measurePreserving_swap (ν := (volume : Measure ℝ)) (μ := (volume : Measure (Fin n → ℝ))))
    let g := fun (z : Fin n → ℝ) (x : ℝ) => (t - ∑ i,z i) -x
    have hg : Measurable (Function.uncurry g) := by unfold g Function.uncurry; fun_prop
    have hs := ih.skew_product hg (ae_of_all _ fun z => (Measure.measurePreserving_sub_left (volume : Measure ℝ) (t-∑ i,z i)).map_eq)
    have htot := h.symm.comp (swap₂.comp (hs.comp (swap₁.comp h)))
    convert htot using 1
    funext u
    obtain ⟨⟨x,z⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => ℝ)).surjective u
    simp [twoBandCarrierVertices,Function.comp_def,MeasurableEquiv.piFinSuccAbove,Fin.insertNthEquiv,Fin.consEquiv,g,Fin.sum_univ_succ,sub_sub,add_comm]

theorem twoBand_carrier_vertex_return {n : ℕ} (t : ℝ) (d : Fin n → OrderedHopStep) (j : Fin n) :
    twoBandCarrierVertices n t (fun i => (d i).1) j = t+(OrderedTwoBandPath.returnPath d).time (j.val+1) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    induction j using Fin.induction with
    | zero =>
      have hs := congrArg Prod.fst (OrderedTwoBandPath.return_vertex_succ d 0)
      have ho := congrArg Prod.fst (OrderedTwoBandPath.return_vertex_origin d)
      simp only [Fin.val_zero,zero_add,Prod.fst_add,Fin.cons_zero,orderedHopClosingStep,Prod.fst_neg,Prod.fst_sum] at hs
      change (OrderedTwoBandPath.returnPath d).time 0 = 0 at ho
      rw [carrier_zero]; simp only [Fin.val_zero,zero_add,hs,ho,zero_add,sub_eq_add_neg]
    | succ j ih =>
      have hs := congrArg Prod.fst (OrderedTwoBandPath.return_vertex_succ d j.castSucc.succ)
      simp only [Fin.val_succ,Fin.coe_castSucc,Prod.fst_add,Fin.cons_succ] at hs
      rw [carrier_adjacent,ih]
      change (t + (OrderedTwoBandPath.returnPath d).time (j.val+1)) + (d j.castSucc).1 = t + (OrderedTwoBandPath.returnPath d).time (j.val+1+1)
      rw [hs,add_assoc]

theorem twoBand_return_origin_window {n : ℕ} (T t : ℝ) (d : Fin n → OrderedHopStep) :
    t ∈ orderedHopSlabOrigins T (fun j : Fin (n+1) => (OrderedTwoBandPath.returnPath d).time j) ↔
      t ∈ Icc (-T/2) (T/2) ∧ ∀ j, twoBandCarrierVertices n t (fun i => (d i).1) j ∈ Icc (-T/2) (T/2) := by
  have ho := congrArg Prod.fst (OrderedTwoBandPath.return_vertex_origin d)
  change (OrderedTwoBandPath.returnPath d).time 0 = 0 at ho
  simp only [orderedHopSlabOrigins,Set.mem_setOf_eq,Fin.forall_fin_succ,Fin.val_zero,Fin.val_succ,ho,add_zero,twoBand_carrier_vertex_return]
  tauto

end UV.SectorPlane
