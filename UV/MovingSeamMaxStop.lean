import UV.OpticalEndpointHopReversal

/-! A bounded stopped transform of successive observations. The newest observation is the first coordinate of each finite history. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}

abbrev History := ℕ → ℝ
def past (a : History) : History := fun k => a (k+1)
theorem past_m : Measurable past := measurable_pi_lambda _ fun _ => measurable_pi_apply _

structure Rule where
  change : ℝ → ℝ → ℝ
  m : Measurable (Function.uncurry change)
  K : ℝ
  pos : 0 ≤ K
  cap : ∀ x y, |change x y| ≤ K
  w : ℕ → ℝ
  unit : ∀ i, |w i| ≤ 1

namespace Rule
variable (D : Rule) (R : ℝ)

def gate (i : ℕ) (z : ℝ) : ℝ := if |z| < R then D.w i else 0

def step (i : ℕ) (q : ℝ × ℝ) (x y : ℝ) : ℝ × ℝ :=
  let z := q.1 + D.gate R i q.1 * D.change x y
  (z,max q.2 |z|)

def stop : ℕ → History → ℝ × ℝ
  | 0, _ => (0,0)
  | i+1, h => D.step R i (stop i (past h)) (h 1) (h 0)

theorem gate_unit (i : ℕ) (z : ℝ) : |D.gate R i z| ≤ 1 := by
  unfold gate
  split
  · exact D.unit i
  simp

theorem gate_m (i : ℕ) : Measurable (D.gate R i) :=
  Measurable.ite (measurableSet_lt measurable_id.abs measurable_const)
    measurable_const measurable_const

theorem stop_m (i : ℕ) : Measurable (D.stop R i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    have h := ih.comp past_m
    have v := D.m.comp (show Measurable (fun a : History => (a 1,a 0)) by fun_prop)
    have g := ((D.gate_m R i).comp h.fst).mul v
    exact (h.fst.add g).prodMk (h.snd.max (h.fst.add g).abs)

theorem stop_bounds (hR : 0 ≤ R) (i : ℕ) (a : History) :
    |(D.stop R i a).1| ≤ (D.stop R i a).2 ∧ (D.stop R i a).2 ≤ R + D.K := by
  induction i generalizing a with
  | zero => simp only [stop,abs_zero]; exact ⟨le_rfl,add_nonneg hR D.pos⟩
  | succ i ih =>
    obtain ⟨hx,hr⟩ := ih (past a)
    refine ⟨le_max_right _ _,max_le hr ?_⟩
    change |(D.stop R i (past a)).1 + D.gate R i (D.stop R i (past a)).1 *
      D.change (a 1) (a 0)| ≤ _
    by_cases h : |(D.stop R i (past a)).1| < R
    · exact (abs_add_le _ _).trans (add_le_add h.le (by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (D.gate_unit R i _)).trans (D.cap _ _)))
    · rw [gate,if_neg h,zero_mul,add_zero]
      exact hx.trans hr

theorem stop_nonneg (hR : 0 ≤ R) (i : ℕ) (a : History) : 0 ≤ (D.stop R i a).2 :=
  (abs_nonneg _).trans (D.stop_bounds R hR i a).1

end Rule

end UV.MovingChargedDepth.Maximal
