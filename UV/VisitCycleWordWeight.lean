import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The finite-slot combinatorial step in the charged determinant cycle
criterion. Incidence records the identity of each individual arrow, so
parallel arrows can carry different operators and different weights. -/

noncomputable section
open Finset Function
namespace UV.VisitCycle

variable {V E : Type*} {src dst : E → V}

/-- An ordered walk of arrows between the charged slots. -/
structure Word (src dst : E → V) (n : ℕ) where
  vertex : Fin (n + 1) → V
  edge : Fin n → E
  starts : ∀ i, src (edge i) = vertex i.castSucc
  ends : ∀ i, dst (edge i) = vertex i.succ


variable {n : ℕ}

/-- Repetition of the endpoint is the sole repeated vertex of a simple
cycle. A one-arrow loop is allowed. -/
def Word.SimpleCycle {l : ℕ} (W : Word src dst l) : Prop :=
  0 < l ∧ W.vertex 0 = W.vertex (Fin.last l) ∧ Injective (fun i : Fin l => W.vertex i.castSucc)

/-- Restrict to a contiguous segment; the arrows and orientations are
those of the original word. -/
def Word.segment (W : Word src dst n) (a l : ℕ) (h : a + l ≤ n) : Word src dst l where
  vertex i := W.vertex ⟨a + i.val, by have := i.isLt; omega⟩
  edge i := W.edge ⟨a + i.val, by have := i.isLt; omega⟩
  starts i := W.starts _
  ends i := W.ends _

private theorem Word.repeated_segment (W : Word src dst n)
    (hrepeat : ∃ i j : Fin (n + 1), i < j ∧ W.vertex i = W.vertex j) :
    ∃ (a l : ℕ) (h : a + l ≤ n), (W.segment a l h).SimpleCycle := by
  classical
  let repeated := fun j : ℕ => ∃ (hj : j ≤ n) (i : ℕ) (hij : i < j),
    W.vertex ⟨i, by omega⟩ = W.vertex ⟨j, by omega⟩
  have hex : ∃ j, repeated j := by
    obtain ⟨i,j,hij,e⟩ := hrepeat
    exact ⟨j.val, Nat.le_of_lt_succ j.isLt, i.val, hij, e⟩
  let b := Nat.find hex
  obtain ⟨hb,a,hab,heq⟩ := Nat.find_spec hex
  change b ≤ n at hb
  change a < b at hab
  have hend : a + (b-a) = b := by omega
  refine ⟨a, b-a, by omega, by omega, ?_, ?_⟩
  · simpa [segment, hend] using heq
  · have distinct {i j : Fin (b-a)} (lt : i < j) :
        W.vertex ⟨a+i.val, by have := i.isLt; omega⟩ ≠
          W.vertex ⟨a+j.val, by have := j.isLt; omega⟩ := by
      intro eq
      have hj := j.isLt
      exact Nat.find_min hex (show a+j.val < b by omega)
        ⟨by omega, a+i.val, Nat.add_lt_add_left lt a, eq⟩
    intro i j eq
    rcases lt_trichotomy i j with hij | same | hji
    · exact False.elim (distinct hij eq)
    · exact same
    · exact False.elim (distinct hji eq.symm)

/-- Every walk of at least the number of slots contains an actual simple
cycle, regardless of the number of parallel arrows between two slots. -/
theorem Word.long_contains_simple_cycle [Fintype V] (W : Word src dst n)
    (hn : Fintype.card V ≤ n) :
    ∃ (a l : ℕ) (h : a + l ≤ n), (W.segment a l h).SimpleCycle := by
  apply repeated_segment
  obtain ⟨i,j,hij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt W.vertex (by simpa using Nat.lt_succ_of_le hn)
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i,j,h,eq⟩
  · exact ⟨j,i,h,eq.symm⟩

/-- Every nonempty closed word also contains a simple cycle, even if the
word is shorter than the number of slots. -/
theorem Word.closed_contains_simple_cycle (W : Word src dst n) (hn : 0 < n)
    (hc : W.vertex 0 = W.vertex (Fin.last n)) :
    ∃ (a l : ℕ) (h : a + l ≤ n), (W.segment a l h).SimpleCycle :=
  repeated_segment W ⟨0,Fin.last n, show (0:ℕ) < n from hn, hc⟩

/-- Sum the physical Schatten weights once per arrow occurrence. -/
def Word.weight (W : Word src dst n) (w : E → ℝ) := ∑ i, w (W.edge i)

theorem Word.segment_weight_le (W : Word src dst n) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    {a l : ℕ} (h : a + l ≤ n) : (W.segment a l h).weight w ≤ W.weight w := by
  let inc : Fin l ↪ Fin n := ⟨fun i => ⟨a+i.val, by have := i.isLt; omega⟩,
    fun i j e => Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)⟩
  have sub : univ.map inc ⊆ univ := subset_univ _
  simpa [inc, weight, segment] using sum_le_sum_of_subset_of_nonneg sub
    (fun (j : Fin n) _ _ => hw (W.edge j))

/-- Directed simple cycles meeting the trace budget imply the same budget
for every sufficiently long or nonempty closed charged word. -/
theorem Word.weight_ge_one [Fintype V] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hcycle : ∀ {l}, ∀ W : Word src dst l, W.SimpleCycle → 1 ≤ W.weight w)
    (W : Word src dst n)
    (h : Fintype.card V ≤ n ∨ (0 < n ∧ W.vertex 0 = W.vertex (Fin.last n))) :
    1 ≤ W.weight w := by
  have hit := h.elim (long_contains_simple_cycle W) (fun ⟨hn,hc⟩ => closed_contains_simple_cycle W hn hc)
  obtain ⟨a,l,hl,hs⟩ := hit
  exact (hcycle _ hs).trans (W.segment_weight_le w hw hl)

end UV.VisitCycle
