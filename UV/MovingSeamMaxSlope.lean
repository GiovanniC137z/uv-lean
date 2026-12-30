import UV.MovingSeamMaxPower

/-! The signed power bound gives a quadratic remainder with a coefficient independent of the number of time steps. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}

def side (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem side_abs (x : ℝ) : |side x| = 1 := by
  unfold side; split_ifs <;> simp

theorem side_self (x : ℝ) : side x * x = |x| := by
  rcases le_or_gt 0 x with h|h
  · simp [side,h,abs_of_nonneg h]
  simp [side,h.not_ge,abs_of_neg h]

theorem side_below (x y : ℝ) : side x * y ≤ |y| :=
  (le_abs_self _).trans_eq (by rw [abs_mul,side_abs,one_mul])

def slope (p x : ℝ) := side x * |x|^p

theorem signed_tangent (hs : 2 ≤ s) (x y : ℝ) :
    |x|^s - |y|^s ≤ s * slope (s-1) x * (x-y) := by
  have h : |x|-|y| ≤ side x*(x-y) := by
    rw [mul_sub,side_self]; exact sub_le_sub_left (side_below x y) _
  refine (tangent (abs_nonneg x) (abs_nonneg y) (show 1 ≤ s by linarith)).trans ?_
  unfold slope
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ s*|x|^(s-1))).trans_eq ?_
  ring

theorem signed_lip (hX : |x| ≤ R) (hY : |y| ≤ R) {p : ℝ} (hp : 1 ≤ p) :
    |slope p x - slope p y| ≤ p * R^(p-1) * |x-y| := by
  have hR := (abs_nonneg _).trans hX
  by_cases h : side x = side y
  · unfold slope
    rw [h,←mul_sub,abs_mul,side_abs,one_mul]
    apply (power_lip (abs_nonneg x) (abs_nonneg y) hX hY hp).trans
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) (by positivity)
  have he : |x-y| = |x| + |y| := by
    unfold side at h
    split_ifs at h with hx hy hy
    · contradiction
    · rw [abs_of_nonneg (by linarith : 0 ≤ x-y),abs_of_nonneg hx,abs_of_neg (lt_of_not_ge hy)]
      ring
    · rw [abs_of_nonpos (by linarith : x-y ≤ 0),abs_of_neg (lt_of_not_ge hx),abs_of_nonneg hy]
      ring
    contradiction
  have hh (u : ℝ) (hu : |u| ≤ R) : |slope p u| ≤ p * R^(p-1) * |u| := by
    rw [slope,abs_mul,side_abs,one_mul,abs_of_nonneg (by positivity),
      power_step (abs_nonneg u) hp]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (Real.rpow_le_rpow (abs_nonneg _) hu (by linarith : 0 ≤ p-1)).trans
      (le_mul_of_one_le_left (by positivity) hp)
  rw [he,mul_add]
  exact (abs_sub _ _).trans (add_le_add (hh x hX) (hh y hY))

theorem remainder (hs : 2 ≤ s) (hX : |x| ≤ R) (hY : |x+v| ≤ R) :
    |x+v|^s ≤ |x|^s + s * slope (s-1) x * v + s*(s-1)*R^(s-2)*v^2 := by
  have h := signed_tangent hs (x+v) x
  rw [add_sub_cancel_left] at h
  have l := signed_lip hY hX (show 1 ≤ s-1 by linarith)
  rw [show s-1-1=s-2 by ring,add_sub_cancel_left] at l
  have m := mul_le_mul_of_nonneg_right l (abs_nonneg v)
  rw [← abs_mul, mul_assoc,←sq,sq_abs] at m
  have g := mul_le_mul_of_nonneg_left ((le_abs_self _).trans m) (by linarith : 0 ≤ s)
  linarith

end UV.MovingChargedDepth.Maximal
