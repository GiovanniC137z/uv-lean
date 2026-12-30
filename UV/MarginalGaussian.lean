import UV.MarginalConvolution
import UV.DetectedMarkCost

/-! Positive detected score. A Gaussian moment at scale R has exact
scaling, even for nonintegral orders. -/
noncomputable section
open Real Set MeasureTheory
namespace UV.Marginal

def radial (m R x : ℝ) := x^(m-1) * exp (-(x/R)^2)
def G (m : ℝ) := ∫ x in Ioi (0:ℝ), radial m 1 x
def weighted (n : ℕ) (m R x : ℝ) := |x|^m * exp (-(x/R)^2) * profile n x

theorem radial_int {m R : ℝ} (hm : 0 < m) (hr : 0 < R) :
    IntegrableOn (radial m R) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=↑(2:ℕ))
    (by linarith : -1 < m-1) (by norm_num) (by positivity : 0 < 1/R^2)
  refine IntegrableOn.congr_fun h (fun x _ => ?_) measurableSet_Ioi
  rw [rpow_natCast,radial]
  ring_nf

theorem G_pos {m : ℝ} (hm : 0 < m) : 0 < G m :=
  UV.SewnScalar.positive_integral (radial_int hm zero_lt_one) (by
    intro x hx; unfold radial; positivity)

theorem radial_integral (m : ℝ) {R : ℝ} (hr : 0 < R) :
    (∫ x in Ioi (0:ℝ), radial m R x) = R^m * G m := by
  have hx := integral_comp_mul_left_Ioi (radial m R) 0 hr
  simp only [mul_zero,smul_eq_mul] at hx
  have e : ∫ x in Ioi (0:ℝ), radial m R (R*x) =
      ∫ x in Ioi (0:ℝ), R^(m-1)*radial m 1 x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x h => ?_
    rw [radial,radial,mul_rpow hr.le (le_of_lt h),mul_div_cancel_left₀ _ hr.ne',
      div_one,mul_assoc]
  rw [e,integral_const_mul,rpow_sub hr,rpow_one] at hx
  unfold G
  field_simp at hx ⊢
  linarith

theorem weighted_pos (n : ℕ) (m R : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < weighted n m R x := mul_pos (mul_pos (rpow_pos_of_pos (abs_pos.mpr hx.ne') _)
      (exp_pos _)) (profile_pos n _)

theorem weighted_symm (n : ℕ) (m R : ℝ) (x : ℝ) :
    weighted n m R |x| = weighted n m R x := by
  simp [weighted,profile,L,size,div_pow]

theorem weight_small {R x : ℝ} (hr : 1 ≤ R) (hx : 0 < x) (h : x ≤ R)
    (m : ℝ) (n : ℕ) :
    exp (-1) * x^m * profile n x ≤ weighted n m R x := by
  have hr0 := zero_lt_one.trans_le hr
  unfold weighted
  rw [abs_of_pos hx,mul_comm (exp _)]
  gcongr
  · exact (profile_pos _ _).le
  · exact pow_le_one₀ (by positivity) ((div_le_one hr0).mpr h)

theorem weight_radial {R x : ℝ} (hx : 0 < x) (m : ℝ) (n : ℕ) :
    weighted n m R x ≤ (L x)^n * radial m R x := by
  unfold weighted profile radial
  rw [abs_of_pos hx,rpow_sub hx,rpow_one,←mul_div_assoc]
  have ep := exp_pos (-(x/R)^2)
  have lp := log_pos x
  have h := size_pos x
  have hw : x ≤ size x := by rw [size,abs_of_pos hx];linarith
  calc
    _ ≤ _ / x := div_le_div_of_nonneg_left (by positivity) hx hw
    _ = _ := by ring

end UV.Marginal
