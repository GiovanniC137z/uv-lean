import UV.HeatLinkScoreRectangle

/-! The optimized ratio is (2−δ)/δ. Completing the square leaves exactly δ²/(1−δ) times the free quadratic form for 0 ≤ δ < 1. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton
variable {n : ℕ} {V : Cube n → ℝ} {δ : ℝ} (h : Curvature V δ)

open Source

def sharp (δ : ℝ) := δ^2 / (1-δ)
theorem sharp_nn (s : δ < 1) : 0 ≤ sharp δ :=
  div_nonneg (sq_nonneg _) (sub_pos.mpr s).le

theorem optimum (d : 0 < δ) (s : δ < 1) (a b : Cube n) :
    δ/2 * ((2-δ)/δ * quad b + ((2-δ)/δ)⁻¹ * quad (b+(2:ℝ) • a))
      ≤ quad b + sharp δ * quad a := by
  have e := sub_pos.mpr s
  have w : 0 < 2-δ := by linarith
  have u := mul_nonneg (show 0 ≤ δ*(1-δ)/(2-δ) by positivity)
    (quad_nonneg (b-(δ/(1-δ)) • a))
  rw [quad_gap] at u
  rw [show b+(2:ℝ) • a = b-(-2:ℝ) • a by module,quad_gap,sharp]
  apply sub_nonneg.mp
  convert u using 1
  field_simp
  ring

include h
theorem translated (d : 0 ≤ δ) (s : δ < 1) (x a b : Cube n) :
    diff V x (a+b) ≤ diff V x a + sharp δ * quad a + quad b := by
  rcases d.eq_or_lt with z | p
  · subst δ
    have g (v : Cube n) : diff V x v = 0 :=
      abs_nonpos_iff.mp (by simpa [diff] using h x v)
    simpa [g,sharp] using quad_nonneg b
  have r : 0 < (2-δ)/δ := div_pos (by linarith) p
  have q := (aspect h (x-(a+b)) b (b+(2:ℝ) • a) r).trans (optimum p s a b)
  rw [rect,show x-(a+b)+b+(b+(2:ℝ) • a) = x+(a+b) by module,
    show x-(a+b)+b=x-a by abel,show x-(a+b)+(b+(2:ℝ) • a)=x+a by module] at q
  unfold diff
  linarith only [q]

theorem comparison (d : 0 ≤ δ) (s : δ < 1) (x u r : Cube n) (t : ℝ) :
    diff V x r + (2*t*probe u r - quad r) ≤ diff V x (t • u) + t^2*quad u*(1+sharp δ) := by
  have g := translated h d s x (t • u) (r-t • u)
  rw [add_sub_cancel,quad_smul,quad_gap] at g
  linarith only [g]


end UV.HeatBulk.Score
