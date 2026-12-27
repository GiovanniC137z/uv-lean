import UV.ContinueRelativeVarianceMarked
import UV.RelativeChordSoftGraph
import Mathlib.Tactic

/-! Real spin traces with momentum routing by the set of labels already
read. The lift is finite (sixteen subsets). It restores the shifted
incoming momentum in every block of the formal logarithm, without a
commutativity assumption on the Dirac matrices. -/

noncomputable section
open MeasureTheory UV.RelativeSoft UV.HeatLinkMarks
open scoped Matrix.Norms.L2Operator
namespace UV.MarkedRay

open private chordWord from UV.ContinueRelativeVarianceMarked

abbrev Slots := Finset (Fin 4)
abbrev Step := Slots → Slots → DiracMatrix
abbrev Lift := Matrix Slots Slots DiracMatrix

def row (s : Slots) : Lift →ₗ[ℚ] DiracMatrix where
  toFun L := ∑ i, L s i
  map_add' L M := by simp only [Matrix.add_apply,Finset.sum_add_distrib]
  map_smul' a L := by simp only [Matrix.smul_apply, RingHom.id_apply, Finset.smul_sum]

def realTrace : DiracMatrix →L[ℝ] ℝ :=
  Complex.reCLM.comp ((Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap.restrictScalars ℝ)

def readTrace : Lift →ₗ[ℚ] ℝ := (realTrace.toLinearMap.restrictScalars ℚ).comp (row ∅)

/-- The incoming propagator is included in the step itself. -/
def lift (A : Step) (s : Slots) : Lift :=
  Matrix.of fun i j => if i ∪ s = j then A i s else 0

def walk (A : Step) (i : Slots) : List Slots → DiracMatrix
  | [] => 1
  | s :: w => A i s * walk A (i ∪ s) w

theorem row_step (A : Step) (i s : Slots) (M : Lift) :
    row i (lift A s * M) = A i s * row (i ∪ s) M := by
  change (∑ j, (lift A s * M) i j) = A i s * ∑ j, M (i ∪ s) j
  simp [lift, Matrix.mul_apply, ite_mul, Finset.mul_sum]

theorem read_word (A : Step) (w : List Slots) (i : Slots) :
    row i (chordWord (lift A) 1 w) = walk A i w := by
  induction w generalizing i with
  | nil =>
    change (∑ j : Slots, (1 : Lift) i j) = (1 : DiracMatrix)
    simp [Matrix.one_apply]
  | cons s w ih => rw [chordWord, mul_one, row_step, ih, walk]

def fourth (A : Step) := markedFourthTraceLog readTrace (lift A) 1 1

theorem fourth_walks (A : Step) :
    fourth A = ∑ a : Fin 4, (-1 : ℝ) ^ a.val / (a.val + 1) *
      ((orderedMarkedPartitions (a.val + 1)).map
        fun w => realTrace (walk A ∅ w)).sum := by
  have he (w : List Slots) : readTrace (chordWord (lift A) 1 w) = realTrace (walk A ∅ w) := by
    change realTrace (row ∅ (chordWord (lift A) 1 w)) = _
    rw [read_word]
  rw [fourth, markedFourthTraceLog_ordered_partitions, inv_one, one_mul]
  simp_rw [he]

theorem walk_bound (A : Step) {D W : ℝ} (hD : 1 ≤ D) (hW : 0 ≤ W) (hw : W ≤ 1)
    (hA : ∀ i s, ‖A i s‖ ≤ D * W) (w : List Slots) (i : Slots) :
    ‖walk A i w‖ ≤ D ^ w.length ∧
    (w ≠ [] → ‖walk A i w‖ ≤ D ^ w.length * W) := by
  induction w generalizing i with
  | nil => simp [walk]
  | cons s w ih =>
    have hd0 := zero_le_one.trans hD
    have h : ‖walk A i (s :: w)‖ ≤ D ^ (s :: w).length * W := by
      rw [walk, List.length_cons, pow_succ]
      exact (norm_mul_le ..).trans ((mul_le_mul (hA i s) (ih (i ∪ s)).1
        (norm_nonneg _) (mul_nonneg hd0 hW)).trans_eq (by ring))
    exact ⟨h.trans (mul_le_of_le_one_right (by positivity) hw), fun _ => h⟩

theorem walk_list_bound (A : Step) {D W : ℝ} (hD : 1 ≤ D) (hW : 0 ≤ W) (hw : W ≤ 1)
    (hA : ∀ i s, ‖A i s‖ ≤ D * W) (a : Fin 4)
    (l : List (List Slots)) (hl : ∀ w ∈ l, w ∈ orderedMarkedPartitions (a.val + 1)) :
    |(l.map fun w => realTrace (walk A ∅ w)).sum| ≤
      (l.length : ℝ) * (‖realTrace‖ * (D ^ 4 * W)) := by
  induction l with
  | nil => simp
  | cons w l ih =>
    have hlen := ((orderedMarkedPartitions_iff _ _).mp (hl w (by simp))).1
    have hw' : w ≠ [] := by intro he; simp [he] at hlen
    have hle : w.length ≤ 4 := by omega
    have htr : |realTrace (walk A ∅ w)| ≤ ‖realTrace‖ * (D ^ 4 * W) := by
      rw [← Real.norm_eq_abs]
      exact (realTrace.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (((walk_bound A hD hW hw hA w ∅).2 hw').trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD hle) hW)) (norm_nonneg _))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    exact (abs_add_le ..).trans ((add_le_add htr (ih (fun w' h => hl w'
      (List.mem_cons_of_mem _ h)))).trans_eq (by ring))

def walkBudget : ℝ :=
  ∑ a : Fin 4, |(-1 : ℝ) ^ a.val / (a.val + 1)| *
    ((orderedMarkedPartitions (a.val + 1)).length : ℝ) * ‖realTrace‖

theorem walkBudget_nonneg : 0 ≤ walkBudget := by unfold walkBudget; positivity

theorem fourth_bound (A : Step) {D W : ℝ} (hD : 1 ≤ D) (hW : 0 ≤ W) (hw : W ≤ 1)
    (hA : ∀ i s, ‖A i s‖ ≤ D * W) :
    |fourth A| ≤ walkBudget * D ^ 4 * W := by
  rw [fourth_walks, walkBudget, Finset.sum_mul, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left
    (walk_list_bound A hD hW hw hA a _ (fun _ h => h)) (abs_nonneg _)).trans_eq (by ring)

local instance walkMeasurable : MeasurableSpace DiracMatrix := borel _
local instance walkBorel : BorelSpace DiracMatrix := ⟨rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Step}

theorem walk_measurable (hA : ∀ i s, Measurable (fun r => A r i s))
    (w : List Slots) (i : Slots) : Measurable (fun r => walk (A r) i w) := by
  induction w generalizing i with
  | nil => exact measurable_const
  | cons s w ih => exact (hA i s).mul (ih (i ∪ s))

theorem fourth_measurable (hA : ∀ i s, Measurable (fun r => A r i s)) :
    Measurable (fun r => fourth (A r)) := by
  have hlist (l : List (List Slots)) :
      Measurable (fun r => (l.map fun w => realTrace (walk (A r) ∅ w)).sum) := by
    induction l with
    | nil => exact measurable_const
    | cons w l ih => exact (realTrace.continuous.measurable.comp (walk_measurable hA w ∅)).add ih
  simp_rw [fourth_walks]
  exact Finset.measurable_sum _ fun a _ => measurable_const.mul (hlist _)

end UV.MarkedRay
