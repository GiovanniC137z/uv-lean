import UV.ParityAnalyticWeight

/-! Cancellation in the difference at two strictly positive
spacelike transfers is uniform down to small proper time. The
individual heat coefficients are still tested without a subtraction. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {b : ℝ → ℝ} {x a M : ℝ}
def contrast (b : ℝ → ℝ) (x a : ℝ) (p : ℝ×ℝ) :=
  heatIntegrand b x p.1 p.2-heatIntegrand b a p.1 p.2

theorem small_exp {s : ℝ} (hs : 0≤s) : |Real.exp (-s)-1|≤s := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)))]
  linarith [Real.add_one_le_exp (-s)]

theorem heat_gap {t h : ℝ} (ht : 0<t) (hh : 0<h) (hx : 0<x) (ha : 0<a) :
    |Real.exp (-t*(h*x))-Real.exp (-t*(h*a))|≤t*h*(x+a) := by
  simp only [neg_mul]
  have he := abs_sub_le (Real.exp (-(t*(h*x)))) 1 (Real.exp (-(t*(h*a))))
  rw [abs_sub_comm 1 _] at he
  exact he.trans ((add_le_add (small_exp (by positivity)) (small_exp (by positivity))).trans_eq
    (by ring))

variable (hb : Measurable b) (hm : ∀ v,|b v|≤M) (hx : 0<x) (ha : 0<a)
  {t u : ℝ} (ht : 0<t) (hu : u∈Ioo (0:ℝ) 1)

include hb hm hx ha ht hu

theorem contrast_small : ‖contrast b x a (t,u)‖≤M*(x+a) := by
  obtain ⟨hh,h1⟩ := parity_feynman_bounds hu
  have hp : 0≤M := (abs_nonneg _).trans (hm 0)
  simp only [contrast,heatIntegrand,←sub_mul,←mul_sub,norm_mul,Real.norm_of_nonneg hh.le]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (show ‖Real.exp (-t*(parityFeynman u*x))-Real.exp (-t*(parityFeynman u*a))‖≤
      t*parityFeynman u*(x+a) by rw [Real.norm_eq_abs];exact heat_gap ht hh hx ha) hh.le)
    (heat_bound hb hm ht) (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = (parityFeynman u*parityFeynman u)*(M*(x+a)) := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (mul_le_one₀ h1 hh.le h1)

theorem contrast_tail : ‖contrast b x a (t,u)‖≤(M/x+M/a)/t^2 := by
  refine (norm_sub_le _ _).trans ((add_le_add (heat_tail hb hm hx ht hu)
    (heat_tail hb hm ha ht hu)).trans_eq ?_)
  rw [Real.rpow_neg ht.le,Real.rpow_two]
  ring

def uniformCost (M x a : ℝ) := 2*(M*(x+a)+(M/x+M/a))

theorem contrast_cost :
    ‖contrast b x a (t,u)‖≤cauchy t*uniformCost M x a := by
  have hp : 0≤M := (abs_nonneg _).trans (hm 0)
  rw [cauchy,uniformCost,inv_mul_eq_div]
  rw [le_div_iff₀ (by positivity)]
  have hs := contrast_small hb hm hx ha ht hu
  have hl := (le_div_iff₀ (sq_pos_of_pos ht)).mp (contrast_tail hb hm hx ha ht hu)
  linarith [show 0≤M*(x+a) by positivity,show 0≤M/x+M/a by positivity]

end UV.ParityFinish
