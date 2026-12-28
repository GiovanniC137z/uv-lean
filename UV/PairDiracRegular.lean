import UV.PairDiracCoefficients
import UV.PairDiracUniform

/-! All labelled expansions with an arbitrary subset of potentials
subtracted at the root are smooth words in the sense of the
translation estimates. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {X ι : Type} [TopologicalSpace X] [DecidableEq ι] {n : ℕ}
    {w : X → ℝ} {u q : X → ι → Momentum} {F : Symbol X}

theorem walk_word (M : Finset ι) (i : ι) (hq : Continuous (fun x => q x i))
    (h : Word X n F) : Word X n (fun x k => walk M (q x) i (F x) k) := by
  by_cases hi : i∈M
  · simp only [walk,if_pos hi,sub_eq_add_neg]
    exact (shift hq h).add h.neg
  · simp only [walk,if_neg hi]
    exact shift hq h

theorem pole_word (s c : Bool) (hw : Continuous w) :
    Word X (if c then 1 else 0) (fun x k => kernel (chooseLine (w x,s) c) k) := by
  cases c
  · simpa [chooseLine] using (Word.pole s hw (p:=fun _ => 0) continuous_const)
  · simpa [chooseLine] using (Word.anchor (p:=fun _ : X => 0) continuous_const)

theorem jets_word (s : Bool) (hw : Continuous w) (hu : ∀ i,Continuous (fun x => u x i))
    (hn : ∀ x i,‖u x i‖≤1) (hq : ∀ i,Continuous (fun x => q x i))
    (M : Finset ι) (cs : List Bool) (S : Finset ι) :
    Word X (grade cs) (fun x k => jet (w x,s) (u x) (q x) M cs S k) := by
  induction cs,S using jet_induct with
  | start S =>
    simp only [jet,grade]
    by_cases h : S=∅
    · simp only [if_pos h];exact .id
    · simp only [if_neg h];exact .vanish _
  | stepper c cs S ih jf =>
    conv => arg 3; ext x k; rw [jet]
    rw [grade]
    refine (pole_word s c hw).mul (ih.add (word_sum S ?_))
    intro i hi
    have h := (Word.spin (hu i) (fun x => hn x i)).mul (walk_word M i (hq i) (jf i hi))
    rw [zero_add] at h
    exact h

end UV.PairPlane.Diagonal
