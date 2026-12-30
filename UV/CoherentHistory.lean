import UV.CoherentLaw

/-! One arrival per independent Gaussian draw. Every successive position uses precisely the previous position and the next independent innovation. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.CoherentVisit
open UV.SewnOverlap
variable {n h : ℕ} {w T : ℝ}



def visits (w : ℝ) : {h : ℕ} → (Fin (h+1) → ℝ) → (Fin (h+1) → Space n) → Fin (h+1) → Space n
  | 0,_,z => z
  | _+1,t,z => Fin.cons (z 0) (visits w (tail t) (rebase w (gap t) z))

theorem first (w : ℝ) (t : Fin (h+1) → ℝ) (z : Fin (h+1) → Space n) :
    visits w t z 0=z 0 := by cases h <;> simp [visits]

theorem recurrence (w : ℝ) (t : Fin (h+1) → ℝ) (z : Fin (h+1) → Space n) (j : Fin h) :
    visits w t z j.succ = stepPosition w (t j.succ - t j.castSucc)
      (visits w t z j.castSucc) (z j.succ) := by
  induction h with
  | zero => exact Fin.elim0 j
  | succ h ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [visits,Fin.cons_succ,first,rebase,Fin.cons_zero,Fin.castSucc_zero,Fin.cons_zero]
      rfl
    · rw [visits,Fin.cons_succ,Fin.castSucc_succ,Fin.cons_succ,ih]
      rw [show rebase w (gap t) z i.succ=z i.succ.succ by simp [rebase,tail]]
      rfl

theorem same_law (hw : 0<w) {t : Fin (h+1) → ℝ} (ht : StrictMono t)
    (n : ℕ) (j : Fin (h+1)) :
    MeasurePreserving (fun z => visits w t z j) (innovations w (h+1) n) (stationary w n) := by
  induction h with
  | zero =>
    exact (independent hw _ _).2 j
  | succ h ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simp_rw [first]
      exact (independent hw _ _).2 0
    · simp_rw [visits,Fin.cons_succ]
      exact (ih (tail_inc ht) i).comp (rebase_law hw (gap_pos ht).le h n)

end UV.CoherentVisit
