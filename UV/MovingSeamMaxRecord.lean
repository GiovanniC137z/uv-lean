import UV.MovingSeamMaxSlope

/-! A pathwise inequality for the running absolute maximum, at every real exponent at least two. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}

def factor (s : ℝ) := (4:ℝ)^(s-1)
def reserve (s x r : ℝ) := r^s/2 - |x| * r^(s-1) + factor s * |x|^s
def linear (s x r : ℝ) := factor s * s * slope (s-1) x - side x * r^(s-1)
def scale (s : ℝ) := factor s * s * (s-1)

theorem factor_pos (s : ℝ) : 0 < factor s := by unfold factor; positivity
theorem scale_pos (hs : 2 ≤ s) : 0 < scale s := by
  have h := factor_pos s
  have : 0 < s-1 := by linarith
  unfold scale; positivity

theorem reserve_initial (hs : 2 ≤ s) : reserve s 0 0 = 0 := by
  simp [reserve,Real.zero_rpow (by linarith : s ≠ 0)]

theorem reserve_lower (hs : 2 ≤ s) (hr : 0 ≤ r) (x : ℝ) :
    r^s/4 ≤ reserve s x r := by
  have h1 : 1 ≤ s := by linarith
  have hrp := power_step hr h1
  have hrn : 0 ≤ r^(s-1) := by positivity
  unfold reserve
  by_cases h : 4 * |x| ≤ r
  · have h2 := mul_le_mul_of_nonneg_right h hrn
    have h3 : 0 ≤ factor s * |x|^s := mul_nonneg (factor_pos s).le (by positivity)
    linarith only [hrp,h2,h3]
  have h4 := Real.rpow_le_rpow hr (le_of_not_ge h) (by linarith : 0 ≤ s-1)
  rw [Real.mul_rpow (by norm_num) (abs_nonneg _)] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (abs_nonneg x)
  rw [power_step (abs_nonneg x) h1]
  unfold factor
  linarith only [h5,Real.rpow_nonneg hr s]

theorem record (hs : 2 ≤ s) (hr : 0 ≤ r) (y : ℝ) :
    (max r |y|)^s - r^s ≤ 2 * |y| * ((max r |y|)^(s-1) - r^(s-1)) := by
  rcases le_total |y| r with h|h
  · rw [max_eq_left h,sub_self,sub_self,mul_zero]
  rw [max_eq_right h]
  have hpow (z : ℝ) (hz : 0 ≤ z) : z^(s-1) = z^(s-2) * z := by
    simpa only [show s-1-1=s-2 by ring] using power_step hz (by linarith : 1 ≤ s-1)
  have hc := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hr h (by linarith : 0 ≤ s-2)) (sq_nonneg |y|)
  have hh := mul_nonneg (Real.rpow_nonneg hr (s-2)) (sq_nonneg (|y|-r))
  rw [power_sq (abs_nonneg y) hs,power_sq hr hs,hpow _ (abs_nonneg y),hpow _ hr]
  linarith only [hc,hh]

theorem reserve_step (hs : 2 ≤ s) (hr : 0 ≤ r) (hX : |x| ≤ R) (hY : |x+v| ≤ R) :
    reserve s (x+v) (max r |x+v|) ≤
      reserve s x r + linear s x r * v + scale s * R^(s-2) * v^2 := by
  have hc := side_below x (x+v)
  rw [mul_add,side_self] at hc
  have hb := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hr (s-1))
  have ha := mul_le_mul_of_nonneg_left (remainder hs hX hY) (factor_pos s).le
  have hf := record hs hr (x+v)
  unfold reserve linear scale
  linarith only [hb,ha,hf]

end UV.MovingChargedDepth.Maximal
