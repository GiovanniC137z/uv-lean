import UV.MagneticReturnAverage

/-! The normalized scalar magnetic return factor and its first
two derivatives, including the removable origin. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace UV.MagneticReturn

def card := avg (fun x t => cosh (t*x))
def card1 := avg (fun x t => t*sinh (t*x))
def card2 := avg (fun x t => t^2*cosh (t*x))

theorem card_jet (x : ℝ) :
    HasDerivAt card (card1 x) x ∧ HasDerivAt card1 (card2 x) x := by
  constructor
  · refine avg_deriv (by unfold Function.uncurry; fun_prop)
      (by unfold Function.uncurry; fun_prop) ?_ x
    intro a t
    simpa [mul_comm] using ((hasDerivAt_id' a).const_mul t).cosh
  refine avg_deriv (by unfold Function.uncurry; fun_prop)
    (by unfold Function.uncurry; fun_prop) ?_ x
  intro a t
  convert (((hasDerivAt_id' a).const_mul t).sinh.const_mul t) using 1
  ring

theorem card_zero : card 0 = 1 ∧ card1 0 = 0 ∧ card2 0 = 1/3 := by
  simp [card,card1,card2,avg,avg_square]

theorem card_closed {x : ℝ} (hx : x ≠ 0) : card x = sinh x / x := by
  have h : (∫ t in (0:ℝ)..x, cosh t) = sinh x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Real.hasDerivAt_sinh t)
      (continuous_cosh.intervalIntegrable _ _),sinh_zero,sub_zero]
  rw [card,avg,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_right cosh hx,zero_mul,one_mul,h,smul_eq_mul,inv_mul_eq_div]

theorem card_ge (x : ℝ) : 1 ≤ card x := by
  rw [←avg_one,card,avg]
  refine integral_mono_ae (integrableOn_const (by simp)) (avg_int (F:=fun x t => cosh (t*x)) (by unfold Function.uncurry; fun_prop)
    x) (.of_forall (fun _ => one_le_cosh _))

theorem card_pos (x : ℝ) : 0 < card x := zero_lt_one.trans_le (card_ge x)

theorem card_bounds (x : ℝ) : |card1 x| ≤ card x ∧ |card2 x| ≤ card x := by
  constructor
  · refine avg_bound (by fun_prop) (by fun_prop) ?_
    intro t ht
    rw [abs_mul,abs_of_pos ht.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (abs_le.mpr ⟨?_,(sinh_lt_cosh _).le⟩)
    simpa only [sinh_neg,cosh_neg,neg_le] using (sinh_lt_cosh (-(t*x))).le
  refine avg_bound (by fun_prop) (by fun_prop) ?_
  intro t ht
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (cosh_pos _).le)]
  exact mul_le_of_le_one_left (cosh_pos _).le (pow_le_one₀ ht.1.le ht.2)

theorem card_growth (x : ℝ) : |x|/4 ≤ card x := by
  have h : (∫ t in Ioc (0:ℝ) 1, t*(|x|/2)) = |x|/4 := by
    rw [integral_mul_const,← intervalIntegral.integral_of_le zero_le_one,integral_id]
    ring
  rw [←h,card,avg]
  refine integral_mono_ae ((show Continuous (fun t : ℝ => t*(|x|/2)) by fun_prop).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self) (avg_int (F:=fun x t => cosh (t*x)) (by unfold Function.uncurry; fun_prop) x) ?_
  filter_upwards [ae_restrict_mem (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with t ht
  rw [←cosh_abs,cosh_eq]
  have b := add_one_le_exp |t*x|
  rw [abs_mul,abs_of_pos ht.1] at b ⊢
  linarith [exp_pos (-(t*|x|))]

end UV.MagneticReturn
