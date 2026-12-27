import UV.ZeroPositionChord

/-! Moving the massive inverse to the right of each contact in a closed
word. No commutation of spin matrices is used. The running set contains
exactly the already inserted labels. -/

noncomputable section
open Finset UV.HeatLinkMarks UV.RelativeSoft
namespace UV.MarkedRay

set_option maxHeartbeats 1000000

def finishAt (i : Slots) : List Slots → Slots
  | [] => i
  | s :: w => finishAt (i ∪ s) w

theorem finish_membership (j : Fin 4) (i : Slots) (w : List Slots) :
    j ∈ finishAt i w ↔ j ∈ i ∨ ∃ s ∈ w, j ∈ s := by
  induction w generalizing i with
  | nil => simp [finishAt]
  | cons s w ih =>
    rw [finishAt, ih]
    simp only [Finset.mem_union, List.mem_cons]
    aesop

theorem marked_closed {n : ℕ} {w : List Slots} (hw : w ∈ orderedMarkedPartitions n)
    (i : Slots) : finishAt i w = univ := by
  rw [eq_univ_iff_forall]
  intro j
  refine (finish_membership j i w).mpr (Or.inr ?_)
  have hj := ((orderedMarkedPartitions_iff n w).mp hw).2.2 j
  obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil (show w.filter (fun s => decide (j ∈ s)) ≠ []
    from fun h => by rw [h] at hj; contradiction)
  exact ⟨s,(List.mem_filter.mp hs).1, of_decide_eq_true (List.mem_filter.mp hs).2⟩

def incomingWord (R : Slots → DiracMatrix) (Y : Step) : Step := fun i s => R i * Y i s
def outgoingWord (R : Slots → DiracMatrix) (Y : Step) : Step := fun i s => Y i s * R (i ∪ s)

theorem slide (R : Slots → DiracMatrix) (Y : Step) (w : List Slots) (i : Slots) :
    R i * walk (outgoingWord R Y) i w = walk (incomingWord R Y) i w * R (finishAt i w) := by
  induction w generalizing i with
  | nil => simp [walk,finishAt]
  | cons s w ih =>
    simp only [walk,finishAt,incomingWord,outgoingWord,mul_assoc]
    have h := ih (i ∪ s)
    unfold incomingWord outgoingWord at h
    rw [h]

theorem slide_trace (R : Slots → DiracMatrix) (Y : Step) (w : List Slots) (i : Slots)
    (hc : R (finishAt i w) = R i) :
    (walk (incomingWord R Y) i w).trace = (walk (outgoingWord R Y) i w).trace := by
  cases w with
  | nil => rfl
  | cons s w =>
    rw [walk,walk,show incomingWord R Y i s = R i * Y i s from rfl,
      show outgoingWord R Y i s = Y i s * R (i ∪ s) from rfl,
      mul_assoc, mul_assoc, slide, Matrix.trace_mul_comm (R i)]
    rw [finishAt] at hc
    rw [hc, mul_assoc]

def routedInverse (m : ℝ) (p : Transfers) (k : OSFourSpace) (i : Slots) :=
  propagator m 0 (k + ∑ j ∈ i, p j)

def bareContact (σ : ℝ) (u : Probes) (p : Transfers) (k : OSFourSpace) : Step :=
  fun i s => if h : s.Nonempty then (vertex u p i s h).contact σ k else 0

theorem incoming_blocks (m σ : ℝ) (u : Probes) (p : Transfers) (k : OSFourSpace) :
    blocks m σ u p k = incomingWord (routedInverse m p k) (bareContact σ u p k) := by
  funext i s
  by_cases h : s.Nonempty
  · simp only [blocks, incomingWord, bareContact, dif_pos h]
    rfl
  · simp [blocks, incomingWord, bareContact, h]

/-- The full signed partition formula in the Y R₀ order used in the
manuscript. The contact separately receives all labels in its block. -/
theorem physical_marked_log {n : ℕ} (hn : 4 ≤ n) {σ : ℝ} (hσ : 0 < σ) (m : ℝ)
    (u : Probes) (p : Transfers) (hp : ∑ j, p j = 0) (k : OSFourSpace) :
    positionLog n m σ u p k =
      ∑ a : Fin 4, (-1 : ℝ) ^ a.val / (a.val + 1) *
        ((orderedMarkedPartitions (a.val + 1)).map fun w =>
          (walk (outgoingWord (routedInverse m p k) (bareContact σ u p k)) ∅ w).trace.re).sum := by
  rw [position_log hn hσ, incoming_blocks, fourth_walks]
  refine Finset.sum_congr rfl fun a _ => congrArg (_ * ·) ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  have hr : routedInverse m p k (finishAt ∅ w) = routedInverse m p k ∅ := by
    rw [marked_closed hw]
    simp [routedInverse, hp]
  exact congrArg Complex.re (slide_trace _ _ _ _ hr)

theorem conserved_pair (q p : OSFourSpace) : ∑ j, (![q,-q,p,-p] : Transfers) j = 0 := by
  simp [Fin.sum_univ_succ]

end UV.MarkedRay
