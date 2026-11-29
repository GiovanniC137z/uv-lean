import UV.ContinueOmegaResultContactTheta
import UV.ExtendNativeHolonomyDeterminant

/-! The off-diagonal heat kernel at h eⱼ on the 2π-periodic four-torus.
The Fourier series uses normalized Haar measure. The positive image
representation keeps the displacement away from the singular diagonal. -/

noncomputable section
open Real MeasureTheory Set
open UV.ContinueNormalHolonomy
namespace UV

private theorem theta_summable {v : ℝ} (hv : 0<v) (a : ℝ) :
    Summable (fun k : ℤ => exp (-v*((k:ℝ)-a)^2)) := by
  apply ((ExtendNativeHolonomy.normalWinding_gaussian_summable (half_pos hv)).mul_left (exp (v*a^2))).of_nonneg_of_le
    (fun _ => (exp_pos _).le)
  intro k
  rw [←exp_add,exp_le_exp]
  nlinarith [mul_nonneg hv.le (sq_nonneg ((k:ℝ)-2*a))]

private theorem theta_pos {v : ℝ} (hv : 0<v) (a : ℝ) : 0<normalTheta v a :=
  (exp_pos _).trans_le ((theta_summable hv a).le_tsum 0 (fun _ _ => (exp_pos _).le))

private theorem theta_unshifted {v : ℝ} (hv : 0<v) (a : ℝ) : normalTheta v a ≤ normalTheta v 0 := by
  by_cases ha : ∃ m : ℤ, a=(m:ℝ)
  · obtain ⟨m,rfl⟩ := ha; exact (normalTheta_integer_shift _ _).le
  · have h := relativeNormalTheta_positive hv (not_exists.mp ha)
    exact le_of_lt (sub_pos.mp h)

private theorem theta_tail {v : ℝ} (hv : 1≤v) : normalTheta v 0 ≤ normalTheta 1 0 := by
  apply (theta_summable (zero_lt_one.trans_le hv) 0).tsum_le_tsum _ (theta_summable zero_lt_one 0)
  intro k
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hv) (sq_nonneg _))

private theorem wilson_image_gap {h : ℝ} (hh : h ∈ Icc (1:ℝ) 2) (k : ℤ) :
    (1/(2*π))^2 ≤ ((k:ℝ)-h/(2*π))^2 := by
  have hπ : 0<2*π := by positivity
  have ha : 1/(2*π) ≤ h/(2*π) := div_le_div_of_nonneg_right hh.1 hπ.le
  have ha' : h/(2*π)+1/(2*π) ≤ 1 := by
    rw [←add_div,div_le_one hπ]
    linarith [hh.2,pi_gt_three]
  have hm : 1/(2*π) ≤ |(k:ℝ)-h/(2*π)| := by
    rcases le_or_gt k 0 with hk|hk
    · apply le_trans _ (neg_le_abs _)
      have hkr : (k:ℝ)≤0 := by exact_mod_cast hk
      linarith
    · apply le_trans _ (le_abs_self _)
      have hkr : 1≤(k:ℝ) := by exact_mod_cast show 1≤k by omega
      linarith
  simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hm 2

/-- Normalized heat kernel on the axis: one displaced and three undisplaced
one-dimensional periodic factors. -/
def wilsonAxisHeat (t h : ℝ) : ℝ :=
  √(π/t) * normalTheta (π^2/t) (h/(2*π)) * (normalTheta t 0)^3

theorem wilson_axis_heat_pos {t : ℝ} (ht : 0<t) (h : ℝ) : 0 < wilsonAxisHeat t h :=
  mul_pos (mul_pos (by positivity) (theta_pos (by positivity) _)) (pow_pos (theta_pos ht _) _)

theorem wilson_axis_heat_fourier {t : ℝ} (ht : 0<t) (h : ℝ) :
    wilsonAxisHeat t h =
      (∑' k : ℤ, exp (-t*(k:ℝ)^2)*cos ((k:ℝ)*h)) * (normalTheta t 0)^3 := by
  have hπ := pi_pos
  have hv : 0<π^2/t := by positivity
  have hz : π/(π^2/t) = t/π := by field_simp
  have hq : -(π^2)/(π^2/t) = -t := by field_simp
  have hp (k : ℤ) : 2*π*(k:ℝ)*(h/(2*π))=(k:ℝ)*h := by field_simp
  rw [wilsonAxisHeat,normalTheta_poisson hv,hz,hq]
  simp_rw [hp]
  rw [←mul_assoc,←sqrt_mul (by positivity),show π/t*(t/π) = 1 by field_simp,sqrt_one,one_mul]

theorem wilson_axis_heat_bounds {t h : ℝ} (ht : 0<t) (hh : h∈Icc (1:ℝ) 2) :
    (t≤1 → wilsonAxisHeat t h ≤ (π/t)^2*(normalTheta 1 0)^4*exp (-(1/(8*t)))) ∧
    (1≤t → wilsonAxisHeat t h ≤ (normalTheta 1 0)^4) := by
  have hπ := pi_pos
  have hT := theta_pos ht 0
  let v := π^2/t
  have hv : 0<v := by dsimp [v]; positivity
  have hv2 : 0<v/2 := half_pos hv
  constructor
  · intro ht1
    have hv1 : 1≤v/2 := by dsimp [v]; rw [div_div, le_div_iff₀ (by positivity)]; nlinarith [pi_gt_three,sq_nonneg (π-3)]
    have he (k : ℤ) :
        exp (-v*((k:ℝ)-h/(2*π))^2) ≤ exp (-(1/(8*t)))*exp (-(v/2)*((k:ℝ)-h/(2*π))^2) := by
      rw [←exp_add,exp_le_exp]
      have heq : v/2*(1/(2*π))^2 = 1/(8*t) := by dsimp [v]; field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left (wilson_image_gap hh k) hv2.le]
    have hTheta : normalTheta v (h/(2*π)) ≤ exp (-(1/(8*t)))*normalTheta 1 0 := by
      calc
        _ ≤ ∑' k : ℤ, exp (-(1/(8*t)))*exp (-(v/2)*((k:ℝ)-h/(2*π))^2) :=
          (theta_summable hv _).tsum_le_tsum he ((theta_summable hv2 _).mul_left _)
        _ = exp (-(1/(8*t)))*normalTheta (v/2) (h/(2*π)) := tsum_mul_left
        _ ≤ _ := mul_le_mul_of_nonneg_left ((theta_unshifted hv2 _).trans (theta_tail hv1)) (exp_pos _).le
    have hT1 := theta_pos zero_lt_one 0
    have hRest := (contact_theta_small ht ht1).2
    dsimp only [wilsonAxisHeat]
    calc
      _ ≤ (√(π/t)*(exp (-(1/(8*t)))*normalTheta 1 0)) * (√(π/t)*normalTheta 1 0)^3 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hTheta (sqrt_nonneg _))
          (pow_le_pow_left₀ hT.le hRest _) (pow_nonneg hT.le _) (by positivity)
      _ = _ := by
        have hh := sq_sqrt (by positivity : 0≤π/t)
        calc
          _ = (√(π/t)^2)^2*(normalTheta 1 0)^4*exp (-(1/(8*t))) := by ring
          _ = _ := by rw [hh]
  · intro ht1
    rw [wilson_axis_heat_fourier ht]
    let f := fun k : ℤ => exp (-t*(k:ℝ)^2)
    have hsum : Summable f := by simpa only [f,sub_zero] using theta_summable ht 0
    have hdom (k : ℤ) : ‖f k*cos ((k:ℝ)*h)‖ ≤ f k := by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (exp_pos _).le]
      exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
    have hcos := (hsum.of_norm_bounded hdom).tsum_le_tsum (fun k => (le_abs_self _).trans (hdom k)) hsum
    have htheta : (∑' k, f k) = normalTheta t 0 := by simp only [normalTheta,sub_zero,f]
    apply le_trans (mul_le_mul_of_nonneg_right (hcos.trans_eq htheta) (pow_nonneg hT.le 3))
    calc
      _ = normalTheta t 0 ^ 4 := by ring
      _ ≤ _ := pow_le_pow_left₀ hT.le (theta_tail ht1) _

end UV
