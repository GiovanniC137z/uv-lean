import UV.FermiLengthWinding
import Mathlib.Analysis.Calculus.SmoothSeries

/-! The first two Wilson-angle derivatives of the heat trace.
The common majorant loses a single power of heat time. -/
noncomputable section
open Set Real MeasureTheory Filter
namespace UV.Length

def wave1 (h t θ : ℝ) (n : Grid) :=
  amplitude h t n * (-sin ((n 0:ℝ)*θ)*(n 0:ℝ))
def wave2 (h t θ : ℝ) (n : Grid) :=
  amplitude h t n * (-cos ((n 0:ℝ)*θ)*(n 0:ℝ)^2)
def price (h t : ℝ) (n : Grid) :=
  (32*t/h^2)*exp (-h^2/(8*t))*exp (-((h/2)^2/(8*t))*sq n)
def waveCost (h t : ℝ) :=
  (32*t/h^2)*exp (-h^2/(8*t))*(shell (h/2)*(1+t^2))

private theorem mul_gauss {x s : ℝ} (hx : 1 ≤ x) (hs : 0 < s) :
    exp (-(8*s)*x)*x ≤ s⁻¹ * exp (-(4*s)) * exp (-s*x) := by
  rw [mul_assoc s⁻¹,←exp_add,← div_eq_inv_mul,le_div_iff₀ hs,mul_assoc]
  have h : x*s ≤ exp (s*x) := by linarith [Real.add_one_le_exp (s*x)]
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans ?_
  rw [←exp_add,exp_le_exp]
  nlinarith

theorem price_bound {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (θ : ℝ) (n : Grid) :
    ‖wave1 h t θ n‖ ≤ price h t n ∧ ‖wave2 h t θ n‖ ≤ price h t n := by
  by_cases hn : n = 0
  · simp only [wave1,wave2,hn,Pi.zero_apply,Int.cast_zero,zero_pow (by decide : 2 ≠ 0),
      mul_zero,norm_zero,and_self]
    unfold price
    positivity
  have he : (n 0 : ℝ)^2 ≤ sq n := Finset.single_le_sum (f:=fun i => (n i:ℝ)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have h1 : |(n 0:ℝ)| ≤ sq n := by nlinarith [sq_abs (n 0:ℝ),gap hn]
  have h2 : amplitude h t n*sq n ≤ price h t n := by
    have hp : 0 < (h/2)^2/(8*t) := by positivity
    have b := mul_gauss (gap hn) hp
    rw [show - (8*((h/2)^2/(8*t))) = -h^2/(4*t) by ring,
      show -(4*((h/2)^2/(8*t))) = -h^2/(8*t) by ring,
      show ((h/2)^2/(8*t))⁻¹ = 32*t/h^2 by field_simp; ring] at b
    exact b
  unfold wave1 wave2 amplitude
  simp only [norm_mul,norm_of_nonneg (exp_pos _).le,norm_neg,Real.norm_eq_abs,abs_pow,sq_abs]
  refine ⟨(mul_le_mul_of_nonneg_left ?_ (exp_pos _).le).trans h2,
    (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le).trans h2⟩
  · exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans h1
  exact (mul_le_of_le_one_left (sq_nonneg _) (abs_cos_le_one _)).trans he

theorem price_sum {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    Summable (price h t) ∧ (∑' n, price h t n) ≤ waveCost h t := by
  refine ⟨(gauss_grid (by positivity : 0 < (h/2)^2/(8*t))).1.mul_left _,?_⟩
  unfold price waveCost
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (grid_bound (half_pos hh) ht) (by positivity)

theorem waves {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (θ : ℝ) :
    HasDerivAt (fun x => ∑' n, wind h t x n) (∑' n, wave1 h t θ n) θ ∧
    HasDerivAt (fun x => ∑' n, wave1 h t x n) (∑' n, wave2 h t θ n) θ ∧
    ‖∑' n, wave1 h t θ n‖ ≤ waveCost h t ∧ ‖∑' n, wave2 h t θ n‖ ≤ waveCost h t := by
  obtain ⟨hp,hc⟩ := price_sum hh ht
  have h1 (x : ℝ) (n : Grid) := (price_bound hh ht x n).1
  have h2 (x : ℝ) (n : Grid) := (price_bound hh ht x n).2
  have b {f : Grid → ℝ} (e : ∀ n, ‖f n‖ ≤ price h t n) : ‖∑' n, f n‖ ≤ waveCost h t := by
    have hf := Summable.of_norm_bounded hp e
    exact (norm_tsum_le_tsum_norm hf.norm).trans ((hf.norm.tsum_le_tsum e hp).trans hc)
  refine ⟨?_,?_,b (h1 θ),b (h2 θ)⟩
  · exact hasDerivAt_tsum (g:=fun n x => wind h t x n) (g':=fun n x => wave1 h t x n)
      hp (fun n x => by
        convert ((((hasDerivAt_id' x).const_mul (n 0:ℝ)).cos).const_mul (amplitude h t n)) using 1
        simp [wave1]) (fun n x => h1 x n) (wind_modes hh ht 0).summable θ
  exact hasDerivAt_tsum (g:=fun n x => wave1 h t x n) (g':=fun n x => wave2 h t x n)
    hp (fun n x => by
      convert (((((hasDerivAt_id' x).const_mul (n 0:ℝ)).sin.neg).mul_const (n 0:ℝ)).const_mul
        (amplitude h t n)) using 1
      simp only [wave2,mul_one]
      ring) (fun n x => h2 x n) (.of_norm_bounded hp (h1 0)) θ

end UV.Length
