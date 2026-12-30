import UV.AngularEquivalence

/-! The full trace adds a logarithm exactly at P = 5. It costs an
arbitrarily small extra power for the sufficiency estimate. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology
namespace UV.DurationCorner

variable {n : ℕ}

open UV.AngularWord

def critical (P : ℝ) := max 1 ((P+3)/8)

theorem critical_pos (P : ℝ) : 0 < critical P := zero_lt_one.trans_le (le_max_left _ _)

theorem F_sandwich (P : ℝ) {t : ℝ} (ht : 0<t) :
    t^(-critical P) ≤ F P t ∧ F P t ≤ t^(-critical P)*(1+|log t|) := by
  have hu : 1≤1+|log t| := le_add_of_nonneg_right (abs_nonneg _)
  unfold F critical
  split
  · rw [max_eq_left (by linarith),rpow_neg_one]
    exact ⟨le_rfl,le_mul_of_one_le_right (by positivity) hu⟩
  split
  · rw [max_eq_left (by linarith),rpow_neg_one]
    exact ⟨le_mul_of_one_le_right (by positivity) hu,le_rfl⟩
  rw [max_eq_right (by linarith),neg_div]
  exact ⟨le_rfl,le_mul_of_one_le_right (by positivity) hu⟩

theorem move_log {b t : ℝ} (ht : t∈Ioc (0:ℝ) 1) (hb : 0<b) :
    1+|log t| ≤ (1+b⁻¹)*t^(-b) := by
  have h1 := log_le_sub_one_of_pos (rpow_pos_of_pos ht.1 (-b))
  rw [log_rpow ht.1] at h1
  rw [abs_of_nonpos (log_nonpos ht.1.le ht.2),add_mul,one_mul]
  have h2 : |log t|≤b⁻¹*t^(-b) := by
    rw [abs_of_nonpos (log_nonpos ht.1.le ht.2),inv_mul_eq_div,le_div_iff₀ hb]
    linarith
  rw [abs_of_nonpos (log_nonpos ht.1.le ht.2)] at h2
  exact add_le_add (one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (by linarith)) h2

theorem F_slack {P b t : ℝ} (ht : t∈Ioc (0:ℝ) 1) (hb : critical P<b) :
    F P t ≤ (1+(b-critical P)⁻¹)*t^(-b) := by
  refine (F_sandwich P ht.1).2.trans ?_
  refine (mul_le_mul_of_nonneg_left (move_log ht (sub_pos.mpr hb)) (rpow_nonneg ht.1.le _)).trans_eq ?_
  rw [mul_left_comm,←rpow_add ht.1,show -critical P+ -(b-critical P)= -b by ring]

end UV.DurationCorner
