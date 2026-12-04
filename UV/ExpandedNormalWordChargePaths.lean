import UV.ExpandedNormalWordMixedKernel
import Mathlib.Logic.Relation

/-! Charged-path control of every within-component coordinate difference.
The estimate is derived from graph reachability, rather than assumed as
an analytic comparison. Repeated edges and loops are permitted.
-/

noncomputable section
open Real
open scoped BigOperators

namespace UV.ExpandedNormalWord

variable {V C : Type*} [Fintype C]

def chargedAdjacent (src dst : C → V) (u v : V) : Prop :=
  ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)

omit [Fintype C] in
theorem chargedAdjacent_symmetric (src dst : C → V) :
    Symmetric (chargedAdjacent src dst) := by
  intro u v h
  rcases h with ⟨e, h | h⟩
  · exact ⟨e, Or.inr h⟩
  · exact ⟨e, Or.inl h⟩

theorem chargeVariation_edge_le (src dst : C → V) (e : C) (x : V → ℝ) :
    |x (src e) - x (dst e)| ≤ chargeVariation src dst x := by
  unfold chargeVariation
  exact Finset.single_le_sum (f := fun edge : C => |x (src edge) - x (dst edge)|)
    (fun edge _ => abs_nonneg (x (src edge) - x (dst edge))) (Finset.mem_univ e)

theorem chargedAdjacent_difference_le (src dst : C → V) {u v : V}
    (h : chargedAdjacent src dst u v) (x : V → ℝ) :
    |x u - x v| ≤ chargeVariation src dst x := by
  rcases h with ⟨e, h | h⟩
  · simpa only [h.1, h.2] using chargeVariation_edge_le src dst e x
  · simpa only [h.1, h.2, abs_sub_comm] using chargeVariation_edge_le src dst e x

/-- Each finite charged path supplies a finite path-length constant,
uniform over all assignments of real depth coordinates. -/
theorem chargedPath_difference_bound (src dst : C → V) {u v : V}
    (h : Relation.ReflTransGen (chargedAdjacent src dst) u v) :
    ∃ n : ℕ, ∀ x : V → ℝ,
      |x v - x u| ≤ (n : ℝ) * chargeVariation src dst x := by
  induction h with
  | refl => exact ⟨0, fun _ => by simp⟩
  | @tail b c _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + 1, ?_⟩
      intro x
      have hstep := chargedAdjacent_difference_le src dst hbc x
      have htriangle := abs_sub_le (x c) (x b) (x u)
      rw [abs_sub_comm (x c) (x b)] at htriangle
      have hprevious := hn x
      push_cast
      nlinarith

/-- Reachability of each vertex from its block representative controls
the sum of all offsets by the actual total charged-edge variation. -/
theorem chargedComponents_offset_bound [Fintype V] {B : Type*}
    (src dst : C → V) (block : V → B) (rep : B → V)
    (hconnected : ∀ v, Relation.ReflTransGen (chargedAdjacent src dst)
      (rep (block v)) v) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : V → ℝ,
      (∑ v, |x v - x (rep (block v))|) ≤ A * chargeVariation src dst x := by
  classical
  choose n hn using fun v => chargedPath_difference_bound src dst (hconnected v)
  let A : ℝ := 1 + ∑ v, (n v : ℝ)
  have hn0 : 0 ≤ ∑ v, (n v : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨A, by dsimp only [A]; linarith, ?_⟩
  intro x
  calc
    _ ≤ ∑ v, (n v : ℝ) * chargeVariation src dst x :=
      Finset.sum_le_sum fun v _ => hn v x
    _ = (∑ v, (n v : ℝ)) * chargeVariation src dst x :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ A * chargeVariation src dst x :=
      mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith)
        (chargeVariation_nonneg src dst x)

end UV.ExpandedNormalWord
