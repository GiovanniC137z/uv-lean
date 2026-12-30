import UV.MovingSeamMaxRecord

/-! Charge small increments to the second conditional moment and large increments to the unconditional fourth moment. The cutoff is arbitrary. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}

def quadratic (s : ℝ) := scale s * (2:ℝ)^(s-2)
def errorPrice (s R ε : ℝ) := scale s * R^(s-2) / ε^2
def largest (s ε r : ℝ) := (max ε r)^(s-2)

theorem quadratic_pos (hs : 2 ≤ s) : 0 < quadratic s :=
  mul_pos (scale_pos hs) (by positivity)

theorem errorPrice_nn (hs : 2 ≤ s) (hR : 0 ≤ R) (ε : ℝ) : 0 ≤ errorPrice s R ε :=
  div_nonneg (mul_nonneg (scale_pos hs).le (by positivity)) (sq_nonneg _)

theorem largest_nn (s : ℝ) {ε : ℝ} (he : 0 < ε) (r : ℝ) :
    0 ≤ largest s ε r := Real.rpow_nonneg (le_max_of_le_left he.le) _

theorem largest_mono (hs : 2 ≤ s) {ε : ℝ} (he : 0 < ε) (hr : r ≤ R) :
    largest s ε r ≤ largest s ε R :=
  Real.rpow_le_rpow (le_max_of_le_left he.le) (max_le_max le_rfl hr) (sub_nonneg.mpr hs)

theorem localized (hs : 2 ≤ s) {ε : ℝ} (he : 0 < ε)
    (hr : |x| ≤ r) (hR : r ≤ R) (hy : |x+v| ≤ R) :
    reserve s (x+v) (max r |x+v|) ≤ reserve s x r + linear s x r * v +
      quadratic s * largest s ε r * v^2 + errorPrice s R ε * v^4 := by
  have hn := (abs_nonneg _).trans hr
  have hu := hn.trans hR
  rcases le_total |v| ε with h|h
  · have h1 : |x| ≤ 2 * max ε r := by linarith [le_max_right ε r]
    have h2 : |x+v| ≤ 2 * max ε r := by
      linarith [abs_add_le x v,le_max_left ε r,le_max_right ε r]
    have hp := reserve_step hs hn h1 h2
    rw [Real.mul_rpow (by norm_num) (le_max_of_le_left he.le)] at hp
    have he' := mul_nonneg (errorPrice_nn hs hu ε) (by positivity : 0 ≤ v^4)
    unfold quadratic largest
    linarith only [hp,he']
  · refine (reserve_step hs hn (hr.trans hR) hy).trans ?_
    have h1 := pow_le_pow_left₀ he.le h 2
    rw [sq_abs] at h1
    have h2 : scale s * R^(s-2)*v^2 ≤ errorPrice s R ε * v^4 := by
      unfold errorPrice
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      have hh := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (mul_nonneg (scale_pos hs).le (by positivity : 0 ≤ R^(s-2))) (sq_nonneg v))
      linarith only [hh]
    have h3 := mul_nonneg (mul_nonneg (quadratic_pos hs).le (largest_nn s he r)) (sq_nonneg v)
    linarith only [h2,h3]

end UV.MovingChargedDepth.Maximal
