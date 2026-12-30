import UV.MovingSeamMaxRemainder

/-! The deterministic absorption parameter depends only on the order. The time and gradient scales stay explicit. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}

def gain (s : ℝ) := 1 + 32 * quadratic s
def fee (s : ℝ) := gain s ^ (s-2)
theorem gain_one (hs : 2 ≤ s) : 1 ≤ gain s := by
  unfold gain; linarith [quadratic_pos hs]

theorem gain_pos (hs : 2 ≤ s) : 0 < gain s := zero_lt_one.trans_le (gain_one hs)

theorem fee_pos (hs : 2 ≤ s) : 0 < fee s :=
  Real.rpow_pos_of_pos (gain_pos hs) _

theorem absorption (hs : 2 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^(s-2) * y^2 ≤ x^s / gain s + fee s * y^s := by
  have hg := gain_pos hs
  have hf := fee_pos hs
  rcases le_total x (gain s*y) with h|h
  · have e := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx h (sub_nonneg.mpr hs)) (sq_nonneg y)
    rw [Real.mul_rpow hg.le hy,mul_assoc,← power_sq hy hs] at e
    exact e.trans (le_add_of_nonneg_left (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hf.le (by positivity)))
  rw [le_div_iff₀ hg,power_sq hx hs,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e := pow_le_pow_left₀ (mul_nonneg hg.le hy) h 2
  rw [mul_pow] at e
  exact (mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_right (le_self_pow₀ (gain_one hs)
    (by decide : (2:ℕ) ≠ 0)) (sq_nonneg _)).trans e)

theorem scaled_absorption (hs : 2 ≤ s) {T ε : ℝ} (hT : 0 < T) (he : 0 < ε)
    (hr : r ≤ R) (hR : 0 ≤ R) (x : ℝ) :
    T * (largest s ε r * x^2) ≤
      (ε^s + R^s)/gain s + fee s * ((√T)^s * |x|^s) := by
  have h := absorption hs (le_max_of_le_left he.le : 0 ≤ max ε r)
    (mul_nonneg (sqrt_nonneg T) (abs_nonneg x))
  rw [mul_pow,sq_sqrt hT.le,sq_abs,Real.mul_rpow (sqrt_nonneg _) (abs_nonneg x)] at h
  have hmax : (max ε r)^s ≤ ε^s + R^s := by
    rcases le_total r ε with h|h
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
    rw [max_eq_right h]
    exact (Real.rpow_le_rpow (he.le.trans h) hr (by linarith : 0 ≤ s)).trans
      (le_add_of_nonneg_left (by positivity))
  have hm := div_le_div_of_nonneg_right hmax (gain_pos hs).le
  unfold largest
  linarith only [h, hm]

end UV.MovingChargedDepth.Maximal
