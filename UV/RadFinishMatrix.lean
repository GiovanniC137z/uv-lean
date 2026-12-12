import UV.RadFinishHeat

/-! Exact matrix entries on finite double-occupation configurations with
all normal rows. The sum runs over every slot and every finite configuration,
including angular transitions. -/

noncomputable section
open Set Real Filter MeasureTheory
open scoped ComplexInnerProductSpace ComplexConjugate Topology ENNReal
namespace UV.RadFinish

variable {I N X : Type} [MeasurableSpace X] {μ : Measure X}
  {S : Slots I} {R : Normal N μ} {P : Hop S R} [DecidableEq I]

def changeSlot (i : I) (d : Finset I) : Finset I :=
  if i ∈ d then d.erase i else insert i d

theorem change_involutive (i : I) : Function.Involutive (changeSlot i) := by
  intro d
  by_cases h : i ∈ d
  · simp [changeSlot,h, Finset.insert_erase h]
  · simp [changeSlot,h]

def toggle (i : I) : Equiv.Perm (Finset I) := (change_involutive i).toPerm _

theorem toggle_empty (i : I) (d : Finset I) (h : i ∉ d) : toggle i d = insert i d := by
  change changeSlot i d = _
  simp [changeSlot,h]

namespace Shift
variable (T : Shift P) (m : ℝ)

def mark (i : I) (d : Finset I) (t : X) : ℂ :=
  if i ∈ d then 0 else P.h i t

def integrand (x y : Pair I N) (i : I) (d : Finset I) (t : X) :=
  mark (P:=P) i d t * conj (wave S R m T.large x (toggle i d) t) *
    wave S R m T.large y d t

def entry (x y : Pair I N) (i : I) (d : Finset I) :=
  ∫ t, T.integrand m x y i d t ∂μ

theorem entry_bound (x y : Pair I N) (i : I) (d : Finset I) :
    Integrable (T.integrand m x y i d) μ ∧
      ‖T.entry m x y i d‖ ≤ tail (S.k i) * (T.cap *
        (‖row x (toggle i d)‖^2+‖row y d‖^2)) := by
  have hi := (T.cost_bound m x (toggle i d)).1
  have hj := (T.cost_bound m y d).1
  have ht := tail_pos (S.k i)
  let f (t : X) := tail (S.k i)*(T.cost m x (toggle i d) t + T.cost m y d t)
  have hf : Integrable f μ := (hi.add hj).const_mul _
  have hp : ∀ᵐ t ∂μ, ‖T.integrand m x y i d t‖ ≤ f t := by
    filter_upwards [T.bound i] with t h
    have h₁ : ‖mark (P:=P) i d t‖ ≤ tail (S.k i)*(T.ε/R.a t^6 + T.D) := by
      unfold mark
      split
      · rw [norm_zero]; exact (norm_nonneg _).trans h
      · exact h
    rw [integrand,norm_mul,norm_mul,RCLike.norm_conj]
    let p := ‖wave S R m T.large x (toggle i d) t‖
    let q := ‖wave S R m T.large y d t‖
    rw [mul_assoc]
    unfold f cost
    change _ * (p*q) ≤ tail (S.k i) * (_ * p^2 + _ * q^2)
    rw [← mul_add, ← mul_assoc (tail (S.k i))]
    exact mul_le_mul h₁ (by nlinarith [sq_nonneg (p-q),sq_nonneg (p+q)])
      (by unfold p q; positivity) ((norm_nonneg _).trans h₁)
  have hm : Measurable (mark (P:=P) i d) := by
    change Measurable (fun t => if i ∈ d then (0:ℂ) else P.h i t)
    by_cases h : i ∈ d
    · simp [h]
    · simpa [h] using P.measurable i
  have ha : AEStronglyMeasurable (T.integrand m x y i d) μ :=
    (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable
      (wave S R m T.large x (toggle i d))).star).mul (Lp.aestronglyMeasurable
        (wave S R m T.large y d))
  refine ⟨hf.mono' ha hp, (norm_integral_le_of_norm_le hf hp).trans ?_⟩
  unfold f
  rw [integral_const_mul, integral_add hi hj, mul_add T.cap]
  exact mul_le_mul_of_nonneg_left (add_le_add (T.cost_bound _ _ _).2 (T.cost_bound _ _ _).2)
    ht.le

def slot (x y : Pair I N) (i : I) := ∑' d, T.entry m x y i d
def directed (x y : Pair I N) := ∑' i, T.slot m x y i

theorem slot_bound (x y : Pair I N) (i : I) :
    Summable (T.entry m x y i) ∧
    ‖T.slot m x y i‖ ≤ tail (S.k i) * (T.cap * (‖x‖^2 + ‖y‖^2)) := by
  have h₁ : HasSum (fun d => ‖row x (toggle i d)‖^2) (‖x‖^2) :=
    ((toggle i).hasSum_iff (f:=fun d => ‖row x d‖^2)).mpr (row_norm x)
  have h₂ := ((h₁.add (row_norm y)).mul_left T.cap).mul_left (tail (S.k i))
  have h₃ := h₂.summable.of_norm_bounded (f:=T.entry m x y i) (fun d => (T.entry_bound m x y i d).2)
  refine ⟨h₃, ?_⟩
  exact tsum_of_norm_bounded h₂ (fun d => (T.entry_bound m x y i d).2)

/-- Budget including all slot momenta. -/
def total : ℝ := T.cap * ∑' i, tail (S.k i)

omit [DecidableEq I] in
theorem total_nn : 0 ≤ T.total :=
  mul_nonneg T.cap_pos.le (tsum_nonneg fun _ => (tail_pos _).le)

theorem directed_bound (x y : Pair I N) :
    Summable (T.slot m x y) ∧ ‖T.directed m x y‖ ≤ T.total * (‖x‖^2+‖y‖^2) := by
  have hs := S.summable.hasSum.mul_right (T.cap * (‖x‖^2+‖y‖^2))
  have ht := hs.summable.of_norm_bounded (f:=T.slot m x y) (fun i => (T.slot_bound m x y i).2)
  refine ⟨ht, ?_⟩
  rw [total, mul_comm T.cap, mul_assoc]
  exact tsum_of_norm_bounded hs (fun i => (T.slot_bound m x y i).2)

theorem add_left (x z y : Pair I N) :
    T.directed m (x+z) y = T.directed m x y + T.directed m z y := by
  rw [directed,directed,directed, ← (T.directed_bound m x y).1.tsum_add
    (T.directed_bound m z y).1]
  apply tsum_congr
  intro i
  rw [slot,slot,slot, ← (T.slot_bound m x y i).1.tsum_add (T.slot_bound m z y i).1]
  apply tsum_congr
  intro d
  rw [entry,entry,entry, ← integral_add (T.entry_bound m x y i d).1 (T.entry_bound m z y i d).1]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (wave S R m T.large x (toggle i d))
    (wave S R m T.large z (toggle i d))] with t h
  simp only [integrand,wave_add,h, Pi.add_apply, map_add, mul_add, add_mul]

theorem add_right (x y z : Pair I N) :
    T.directed m x (y+z) = T.directed m x y + T.directed m x z := by
  rw [directed,directed,directed, ← (T.directed_bound m x y).1.tsum_add
    (T.directed_bound m x z).1]
  apply tsum_congr
  intro i
  rw [slot,slot,slot, ← (T.slot_bound m x y i).1.tsum_add (T.slot_bound m x z i).1]
  apply tsum_congr
  intro d
  rw [entry,entry,entry, ← integral_add (T.entry_bound m x y i d).1 (T.entry_bound m x z i d).1]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (wave S R m T.large y d) (wave S R m T.large z d)] with t h
  simp only [integrand,wave_add,h, Pi.add_apply, mul_add]

theorem smul_left (c : ℂ) (x y : Pair I N) :
    T.directed m (c • x) y = conj c * T.directed m x y := by
  simp only [directed,slot,entry,← tsum_mul_left,← integral_const_mul]
  refine tsum_congr fun i => tsum_congr fun d => integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (wave S R m T.large x (toggle i d))] with t h
  simp only [integrand,wave_smul,h, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

theorem smul_right (c : ℂ) (x y : Pair I N) :
    T.directed m x (c • y) = c * T.directed m x y := by
  simp only [directed,slot,entry,← tsum_mul_left,← integral_const_mul]
  refine tsum_congr fun i => tsum_congr fun d => integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (wave S R m T.large y d)] with t h
  simp only [integrand,wave_smul,h, Pi.smul_apply, smul_eq_mul]
  ring

end Shift
end UV.RadFinish
