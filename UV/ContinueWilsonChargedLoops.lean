import UV.ContinueWilsonVisitMixedSewing
import UV.ContinueWilsonVisitDepthLaw

/-! Uniform charged sums on the locked four-torus. Each offset is the
integer momentum transferred up to that visit, in the original carrier coordinates. -/

noncomputable section
open Finset
open scoped ENNReal
namespace UV

/-- Charged inverse without the common scalar mass factor. -/
def wilsonChargedFactor (k : Fin 4 → ℤ) : ℝ := 1 / (1 + ∑ j, (k j : ℝ)^2)^2

theorem wilson_charged_factor_range (k : Fin 4 → ℤ) :
    0 < wilsonChargedFactor k ∧ wilsonChargedFactor k ≤ 1 := by
  have hs : 0 ≤ ∑ j, (k j : ℝ)^2 := sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨by unfold wilsonChargedFactor; positivity,
    (div_le_one (sq_pos_of_pos (by linarith))).mpr (by nlinarith [sq_nonneg (∑ j, (k j : ℝ)^2)])⟩

theorem wilson_charged_square_budget :
    (∑' k : Fin 4 → ℤ, ENNReal.ofReal ((wilsonChargedFactor k)^2)) ≤
      (ENNReal.ofReal wilsonAxisSum)^4 := by
  rw [←wilson_axis_sum_finite,←wilson_joint_visit_sum]
  apply ENNReal.tsum_le_tsum
  intro k
  rw [←ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  let s : ℝ := 1 + ∑ j, (k j : ℝ)^2
  have hs : 0<s := by dsimp [s]; positivity
  have hcoord (i : Fin 4) : 1 + (k i:ℝ)^2 ≤ s :=
    add_le_add_left (single_le_sum (f:=fun j => (k j : ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ i)) 1
  calc
    _ = ∏ _ : Fin 4, 1 / s := by simp [wilsonChargedFactor, s]; ring
    _ ≤ _ := prod_le_prod (fun _ _ => by positivity) fun i _ =>
      one_div_le_one_div_of_le (by positivity) (hcoord i)

/-- Every trace with at least two visits has a common finite bound.
The offsets and the number of further visits are arbitrary. -/
theorem wilson_charged_many_visit_bound {n : ℕ} (a b : Fin 4 → ℤ) (other : Fin n → Fin 4 → ℤ) :
    (∑' k, ENNReal.ofReal (wilsonChargedFactor (k+a) * wilsonChargedFactor (k+b) *
      ∏ i, wilsonChargedFactor (k+other i))) ≤ (ENNReal.ofReal wilsonAxisSum)^4 := by
  let f := wilsonChargedFactor
  let S := ∑' k, ENNReal.ofReal ((f k)^2)
  have shift (v : Fin 4 → ℤ) : (∑' k, ENNReal.ofReal ((f (k+v))^2)) = S :=
    (Equiv.addRight v).tsum_eq (fun k => ENNReal.ofReal ((f k)^2))
  calc
    _ ≤ ∑' k, ENNReal.ofReal (1/2) *
          (ENNReal.ofReal ((f (k+a))^2) + ENNReal.ofReal ((f (k+b))^2)) := by
      apply ENNReal.tsum_le_tsum
      intro k
      rw [←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),←ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have hp : (∏ i, wilsonChargedFactor (k+other i)) ≤ 1 :=
        prod_le_one (fun _ _ => (wilson_charged_factor_range _).1.le) (fun _ _ => (wilson_charged_factor_range _).2)
      apply (mul_le_of_le_one_right (mul_nonneg (wilson_charged_factor_range _).1.le
        (wilson_charged_factor_range _).1.le) hp).trans
      change f (k+a) * f (k+b) ≤ _
      nlinarith [sq_nonneg (f (k+a)-f (k+b))]
    _ = S := by
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_add,shift,shift,←two_mul,←mul_assoc]
      rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
      norm_num
    _ ≤ _ := wilson_charged_square_budget

end UV
