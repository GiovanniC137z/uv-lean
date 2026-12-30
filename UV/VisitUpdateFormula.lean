import UV.VisitElimination

/-! The Schur update at actual Hilbert-space slots, including sources.
The block relation is equivalent in both directions even on a zero slot. -/
noncomputable section
namespace UV.VisitCycle
variable {V : Type*} {H : V → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]

/-- Eliminate the row of the pivot in the inhomogeneous system, then
substitute the result into every other active row of the original system. -/
theorem schur_row_equivalence (A : Table H) (v : V) (S : Finset V)
    (small : ‖A v v‖ < 1) (x f : ∀ i, H i) (y : H v) :
    (y - A v v y - ∑ j ∈ S, A v j (x j) = f v ∧
      ∀ i ∈ S, x i - A i v y - ∑ j ∈ S, A i j (x j) = f i) ↔
    (y = solve (A v v) (f v + ∑ j ∈ S, A v j (x j)) ∧
      ∀ i ∈ S, x i - ∑ j ∈ S, step A v i j (x j) =
        f i + A i v (solve (A v v) (f v))) := by
  have pivot : y - A v v y - ∑ j ∈ S, A v j (x j) = f v ↔
      y = solve (A v v) (f v + ∑ j ∈ S, A v j (x j)) := by
    rw [sub_eq_iff_eq_add]
    constructor
    · intro e
      rw [← e, solve_left small]
    · intro e
      rw [e, solve_right small]
  rw [pivot]
  apply and_congr_right
  intro e
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  simp only [e, step, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    map_add, map_sum, Finset.sum_add_distrib]
  rw [← sub_eq_iff_eq_add]
  abel_nf

end UV.VisitCycle
