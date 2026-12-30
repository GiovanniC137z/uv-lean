import UV.RootMovingCost

/-! Exact convergence tests for the Gaussian midpoint excursion. -/
noncomputable section
open Real Set MeasureTheory
namespace UV.RootVisits

theorem moving_test {n : ℕ} (hn : 0 < n) {T β γ : ℝ}
    (hT : 0 < T) (hb : 0 < β) (hg : 0 ≤ γ) :
    IntegrableOn (excursion n T β γ) (Ioc 0 (T/exp 1)) ↔
      (n:ℝ)/2 < β ∨ (β = (n:ℝ)/2 ∧ (n:ℝ)/2 < γ) := by
  let a := (n:ℝ)/2
  let f := logPower T (β-a) (a-1-γ)
  obtain ⟨c,C,hc,hC,h⟩ := moving_cost hn hT hb hg
  have ef : IntegrableOn f (Ioc 0 (T/exp 1)) ↔ (n:ℝ)/2 < β ∨ (β = (n:ℝ)/2 ∧ (n:ℝ)/2 < γ) := by
    rw [log_power_test hT,sub_pos,sub_eq_zero,show a-1-γ < -1 ↔ a < γ by constructor <;> intro hj <;> linarith only [hj]]
  rw [←ef]
  constructor
  · intro e
    refine Integrable.mono' (e.const_mul c⁻¹) (by unfold f logPower;fun_prop) ?_
    filter_upwards [ae_restrict_mem (s:=Ioc 0 (T/exp 1)) measurableSet_Ioc] with t ht
    rw [norm_of_nonneg (show 0 ≤ f t from (model_pos ht _ _).le),le_inv_mul_iff₀ hc]
    exact (h t ht).1
  intro e
  refine Integrable.mono' (e.const_mul C) (moving_measurable hn hb hg) ?_
  filter_upwards [ae_restrict_mem (s:=Ioc 0 (T/exp 1)) measurableSet_Ioc] with t ht
  have hp : 0 ≤ excursion n T β γ t :=
    (mul_nonneg hc.le (model_pos ht _ _).le).trans (h t ht).1
  rw [norm_of_nonneg hp]
  exact (h t ht).2

theorem first_test {n : ℕ} (hn : 0 < n) {T β : ℝ} (hT : 0 < T) (hb : 0 < β) :
    IntegrableOn (excursion n T β 0) (Ioc 0 (T/exp 1)) ↔ (n:ℝ)/2 < β := by
  rw [moving_test hn hT hb le_rfl]
  simp [show ¬(n:ℝ)/2 < 0 from not_lt_of_ge (by positivity)]

/-- For negative γ the event is automatically full wherever the
proposed squared radius becomes negative. Enlarging the event can only
increase the absolute cost, which already diverges for γ = 0. -/
theorem critical_test {n : ℕ} (hn : 0 < n) {T : ℝ} (hT : 0 < T) (γ : ℝ) :
    IntegrableOn (excursion n T ((n:ℝ)/2) γ) (Ioc 0 (T/exp 1)) ↔ (n:ℝ)/2 < γ := by
  let a := (n:ℝ)/2
  have ha : 0 < a := by unfold a;positivity
  rcases le_total 0 γ with hg|hg
  · rw [moving_test hn hT ha hg]
    change (a < a ∨ a = a ∧ a < γ) ↔ a < γ
    simp
  rw [iff_false_intro (not_lt_of_ge (hg.trans ha.le)),iff_false]
  intro e
  suffices h : IntegrableOn (excursion n T a 0) (Ioc 0 (T/exp 1)) from
    (lt_irrefl a) ((first_test hn hT ha).mp h)
  obtain ⟨c,C,hc,_,h⟩ := moving_cost hn hT ha (le_refl (0:ℝ))
  refine Integrable.mono' e (moving_measurable hn ha le_rfl) ?_
  filter_upwards [ae_restrict_mem (s:=Ioc 0 (T/exp 1)) measurableSet_Ioc] with t ht
  have hp : 0 ≤ excursion n T a 0 t :=
    (mul_nonneg hc.le (model_pos ht _ _).le).trans (h t ht).1
  rw [norm_of_nonneg hp]
  unfold excursion
  exact mul_le_mul_of_nonneg_left (probability_antitone hn ht.1
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hg (log_nonneg (log_one ht)))))
      (rpow_nonneg ht.1.le _)

end UV.RootVisits
