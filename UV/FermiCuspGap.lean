import UV.FermiAngleLog

/-! At large heat time the nonzero Fourier modes have a uniform gap
on the Wilson-angle chart (−1,1). -/
noncomputable section
open Set Real MeasureTheory
namespace UV.Length

def mode (h t : ℝ) (n : Grid) (θ : ℝ) := exp (-t*momSq h θ n)
def modeD (h t : ℝ) (n : Grid) (θ : ℝ) :=
  mode h t n θ * ((-2*t/h^2)*(2*π*(n 0 : ℝ)+θ))
def regularMode (h t : ℝ) (n : Grid) (θ : ℝ) := if n = 0 then 0 else mode h t n θ
def regularD (h t : ℝ) (n : Grid) (θ : ℝ) := if n = 0 then 0 else modeD h t n θ
def priceGap (h : ℝ) (n : Grid) := 4 * exp (-(1/(2*h^2))*sq n)

theorem mode_zero (h t θ : ℝ) :
    mode h t 0 θ = exp (-(|θ|/h)^2*t) := by
  unfold mode momSq
  simp [Fin.sum_univ_succ,div_pow]
  ring

theorem mode_deriv (h t θ : ℝ) (n : Grid) : HasDerivAt (mode h t n) (modeD h t n θ) θ := by
  have d : HasDerivAt (fun x => momSq h x n) (2/h^2*(2*π*(n 0 : ℝ)+θ)) θ := by
    simp only [momSq,Fin.sum_univ_succ,Fin.succ_ne_zero,↓reduceIte]
    convert (((hasDerivAt_id' θ).const_add (2*π*(n 0:ℝ))).div_const h |>.pow 2).add_const _ using 1
    norm_num
    ring
  convert (d.const_mul (-t)).exp using 1
  unfold modeD mode
  ring

private theorem low {k : ℤ} {θ : ℝ} (hθ : θ ∈ Ioo (-1:ℝ) 1) :
    (k:ℝ)^2 ≤ (2*π*(k:ℝ)+θ)^2 := by
  by_cases hk : k = 0
  · simpa [hk] using sq_nonneg θ
  rcases lt_or_gt_of_ne hk with hl|hr
  · have hn : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have h : 2*π*(k:ℝ)+θ ≤ k := by nlinarith [pi_gt_three,hθ.2]
    nlinarith
  have hn : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have h : (k:ℝ) ≤ 2*π*(k:ℝ)+θ := by nlinarith [pi_gt_three,hθ.1]
  nlinarith

theorem gap_shift {h θ : ℝ} (hh : 0 < h) (hθ : θ ∈ Ioo (-1:ℝ) 1) (n : Grid) :
    sq n ≤ momSq h θ n * h^2 := by
  unfold momSq sq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [div_pow,div_mul_cancel₀ _ (by positivity)]
  exact low (by split;exact hθ;norm_num)

theorem regular_bound {h t θ : ℝ} (hh : 0 < h) (ht : 1 ≤ t) (hθ : θ ∈ Ioo (-1:ℝ) 1)
    (n : Grid) : ‖regularD h t n θ‖ ≤ priceGap h n := by
  by_cases hn : n = 0
  · simp only [regularD,if_pos hn,norm_zero,priceGap]
    positivity
  have hg := gap_shift hh hθ n
  have h1 := (gap hn).trans hg
  have hx : 0 < momSq h θ n := pos_of_mul_pos_left (by linarith : 0 < momSq h θ n*h^2)
    (sq_nonneg _)
  have hu : (2*π*(n 0:ℝ)+θ)^2 ≤ momSq h θ n*h^2 := by
    unfold momSq
    rw [Finset.sum_mul]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f:=fun i : Fin 4 =>
      ((2*π*(n i:ℝ)+if i=0 then θ else 0)/h)^2*h^2) (fun _ _ => by positivity)
        (Finset.mem_univ 0))
    simp only [↓reduceIte,div_pow,div_mul_cancel₀ _ (by positivity : h^2 ≠ 0)]
  have hq : |2*π*(n 0:ℝ)+θ| ≤ momSq h θ n*h^2 := by
    nlinarith [sq_abs (2*π*(n 0:ℝ)+θ)]
  have ht0 : 0 < t := by linarith
  simp only [regularD,if_neg hn,modeD,mode,norm_mul,norm_div,norm_of_nonneg (exp_pos _).le,
    norm_neg,norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),norm_of_nonneg ht0.le,
    norm_of_nonneg (sq_nonneg h),norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by positivity :
    0 ≤ 2*t/h^2)) (exp_pos _).le).trans ?_
  rw [show 2*t/h^2*(momSq h θ n*h^2) = 4*(t*momSq h θ n/2) by field_simp; ring]
  have h2 : t*momSq h θ n/2 ≤ exp (t*momSq h θ n/2) := by
    linarith [add_one_le_exp (t*momSq h θ n/2)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤4))
    (exp_pos _).le).trans ?_
  rw [mul_left_comm _ (4:ℝ),←exp_add,priceGap]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
  rw [neg_mul,one_div,neg_mul,inv_mul_eq_div,le_neg,neg_add,neg_neg,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hx.le ht) (sq_nonneg h)]

end UV.Length
