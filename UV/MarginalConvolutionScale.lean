import UV.MarginalConvolutionMass

/-! Single majorant for the central region and both tails. All
constants are uniform in the routed value s, including at zero. -/
noncomputable section
open MeasureTheory Real Set
namespace UV.Marginal

def cost (n : ℕ) := 2*8^n*(n.factorial:ℝ)

theorem cost_floor (n : ℕ) : 2*3^n ≤ cost n := by
  unfold cost
  have h : (1:ℝ) ≤ (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (3:ℝ)≤8)
    n) (by norm_num : (0:ℝ)≤2)).trans (le_mul_of_one_le_right (by positivity) h)

theorem cost_pos (n : ℕ) : 0 < cost n := lt_of_lt_of_le (by positivity) (cost_floor n)

theorem size_triangle (x y : ℝ) : size (x+y) ≤ size x+size y := by
  unfold size; linarith [abs_add_le x y]

private theorem middle {s z : ℝ} (hz : |z| ≤ 2*size s) : L z ≤ 3*L s := by
  have a : 2+|z| ≤ 2*(2+|s|) := by unfold size at hz; linarith
  have b := log_le_log (by positivity : 0 < 2+|z|) a
  rw [log_mul (by norm_num) (by positivity)] at b
  unfold L
  linarith [log_le_log (by norm_num : (0:ℝ)<2) (le_add_of_nonneg_right (abs_nonneg s)),
    Real.log_pos (by norm_num : (1:ℝ)<2)]

private theorem outside {s t z : ℝ} (ht : size s < t) (hz : |z| ≤ 2*t) (n : ℕ) :
    L z^n ≤ cost n*(L s)^n * (t/size s)^(1/2:ℝ) := by
  have hr := size_pos s
  have h0 := hr.trans ht
  let q := t/size s
  have hq : 1 < q := (one_lt_div hr).mpr ht
  have hq0 : 0 < q := zero_lt_one.trans hq
  have b : 2+|z| ≤ 2*(2+|s|)*q := by
    have bq : size s*q = t := mul_div_cancel₀ t hr.ne'
    have j : (2+|s|)*q = t+q := by unfold size at bq;linarith
    linarith
  have p := log_le_log (by positivity : 0 < 2+|z|) b
  rw [log_mul (by positivity) hq0.ne',log_mul (by norm_num) (by positivity)] at p
  have hL := log_ge s
  have h2 : log 2 ≤ L s := log_le_log (by norm_num) (le_add_of_nonneg_right (abs_nonneg _))
  have hv : L z ≤ 8*L s * ((log q+1)/2) := by
    change L z ≤ log 2 + L s + log q at p
    nlinarith [Real.log_pos hq]
  have hp := pow_div_factorial_le_exp ((log q+1)/2) (by linarith [Real.log_pos hq]) n
  rw [div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ)),
    show (log q+1)/2 = log q * (1/2:ℝ) + 1/2 by ring, exp_add,
    ← Real.rpow_def_of_pos hq0] at hp
  have e : exp (1/2) ≤ 2 := by rw [← le_log_iff_exp_le (by norm_num : (0:ℝ)<2)];linarith [log_two_gt_d9]
  refine (pow_le_pow_left₀ (log_pos z).le hv n).trans ?_
  rw [mul_pow,mul_pow,show (log q+1)/2 = log q * (1/2:ℝ) + 1/2 by ring]
  refine (mul_le_mul_of_nonneg_left hp (by have := log_pos s; positivity)).trans ?_
  change _ ≤ cost n * (L s)^n * q^(1/2:ℝ)
  unfold cost
  have hl := log_pos s
  have P : 0 ≤ 8^n*(L s)^n*q^(1/2:ℝ)*(n.factorial:ℝ) := by positivity
  linarith [mul_le_mul_of_nonneg_left e P]

theorem scale_bound {s x y z : ℝ} (hxy : s = x+y) (hx : |x| ≤ |y|) (hz : |z| ≤ |y|)
    (n : ℕ) :
    (L z)^n / (size x*size y) ≤ cost n * (L s)^n * K (size s) x := by
  have hr := size_pos s
  have h1 := size_pos x
  have h2 := size_pos y
  have hw : |y| ≤ |s| + |x| := by
    rw [show y=s-x by linarith]
    exact abs_sub _ _
  have h3 := log_pos s
  have h4 := cost_pos n
  unfold K split
  split
  next ht =>
    have b : L z ≤ 3*L s := middle (by unfold size at *; linarith)
    have c : size s ≤ 2*size y := by
      have a := size_triangle x y
      rw [←hxy] at a
      unfold size at *
      linarith
    have q := pow_le_pow_left₀ (log_pos _).le b n
    rw [mul_pow] at q
    refine (div_le_div_of_nonneg_right q (by positivity : 0 ≤ size x*size y)).trans ?_
    change _ ≤ cost n * L s^n * (1/size s * (1/size x))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (cost_floor n) (by positivity)) (by positivity))
    field_simp
    nlinarith
  next ht =>
    have t := lt_of_not_ge ht
    have u : 0 < |x| := hr.trans t
    have v := outside t (z:=z) (by unfold size at t; linarith) n
    have p := mul_le_mul (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (a:=|x|))
      (show |x| ≤ size y by unfold size; linarith) u.le h1.le
    refine (div_le_div₀ (by positivity) v (by positivity : 0 < |x| * |x|) p).trans_eq ?_
    rw [div_rpow u.le hr.le,rpow_neg hr.le,show (-(3/2):ℝ) = 1/2 - ↑(2:ℕ) by norm_num,
      rpow_sub u,rpow_natCast]
    ring

end UV.Marginal
