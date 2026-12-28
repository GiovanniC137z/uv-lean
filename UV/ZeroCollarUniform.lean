import UV.ZeroCollarAngular

/-! A uniform two-stage comparison. The sum may be truncated before the small-time limit, with a tail bound independent of the small parameter. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {F G : ℝ → ℝ} {a s : ℝ}

theorem local_difference (_hs : 0≤s) (h : ∀ x,0≤x → |F x-G x|≤9*s) (a j : ℝ) :
    |paired F a j-paired G a j|≤36*s := by
  have h₁ := abs_le.mp (h _ (sq_nonneg j))
  have h₂ := abs_le.mp (h _ (sq_nonneg (j+a)))
  have h₃ := abs_le.mp (h _ (sq_nonneg (j-a)))
  unfold paired
  rw [abs_le]
  constructor <;> linarith

theorem finite_difference (hs : 0≤s) (h : ∀ x,0≤x → |F x-G x|≤9*s) (a : ℝ) (n : ℕ) :
    |partialLoss F a n-partialLoss G a n|≤(18+36*n)*s := by
  induction n with
  | zero =>
    have h₁ := abs_le.mp (h 0 le_rfl)
    have h₂ := abs_le.mp (h _ (sq_nonneg a))
    simp only [partialLoss,Finset.range_zero,Finset.sum_empty,add_zero,Nat.cast_zero,mul_zero,abs_le]
    constructor <;> linarith
  | succ n ih =>
    have he : partialLoss F a (n+1)-partialLoss G a (n+1)=
        (partialLoss F a n-partialLoss G a n)+
          (paired F a ((n:ℝ)+1)-paired G a ((n:ℝ)+1)) := by
      rw [←partial_step,←partial_step]
      ring
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add ih (local_difference hs h _ _)).trans_eq
      (by push_cast;ring))

theorem all_difference (hF : Control F) (hG : Control G)
    (h₁ : ∀ b,Summable (sample F b)) (h₂ : ∀ b,Summable (sample G b))
    (hs : 0≤s) (h : ∀ x,0≤x → |F x-G x|≤9*s) (a : ℝ) {n : ℕ} (hn : 1≤n) :
    |loss F a-loss G a|≤1080/√(n:ℝ)+(18+36*n)*s := by
  have ha := Int.fract_nonneg a
  have hb := (Int.fract_lt_one a).le
  have hx := abs_le.mp (angular_tail hF ha hb h₁ hn)
  have hy := abs_le.mp (angular_tail hG ha hb h₂ hn)
  have hz := abs_le.mp (finite_difference hs h (Int.fract a) n)
  rw [←loss_frac F a,←loss_frac G a,abs_le]
  simp only [div_eq_mul_inv] at hx hy ⊢
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]

end UV.QuarticTrace