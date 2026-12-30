import UV.MarginalPositiveLower

/-! For m=0 the central interval contributes one more logarithm. -/
noncomputable section
open Real Set MeasureTheory Filter
namespace UV.Marginal

def J (n : ℕ) (x : ℝ) := log (1+x)^n/(1+x)

theorem primitive (n : ℕ) {R : ℝ} (hr : 0 < R) :
    IntegrableOn (J n) (Ioc 0 R) ∧
    (∫ x in Ioc 0 R, J n x) = log (1+R)^(n+1)/((n:ℝ)+1) := by
  have hc : ContinuousOn (J n) (Icc 0 R) := by
    have d : ∀ x ∈ Icc 0 R, 1+x ≠ 0 := fun x hx => by linarith [hx.1]
    exact (((continuousOn_const.add continuousOn_id).log d).pow _).div
      (continuousOn_const.add continuousOn_id) d
  have hi : IntegrableOn (J n) (Ioc 0 R) := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine ⟨hi,?_⟩
  have hd (x : ℝ) (hx : x ∈ uIcc 0 R) :
      HasDerivAt (fun x : ℝ => log (1+x)^(n+1)/((n:ℝ)+1)) (J n x) x := by
    rw [uIcc_of_le hr.le] at hx
    have h : 0 < 1+x := by linarith [hx.1]
    convert ((((hasDerivAt_id' x).const_add 1).log h.ne').pow (n+1)).div_const ((n:ℝ)+1) using 1
    simp only [J,Nat.cast_add,Nat.cast_one,add_tsub_cancel_right]
    field_simp
  rw [←intervalIntegral.integral_of_le hr.le,intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr hi)]
  simp

theorem no_mark_center {R : ℝ} (hr : 0 < R) (n : ℕ) :
    IntegrableOn (weighted n 0 R) (Ioc 0 R) ∧
    (∫ x in Ioc 0 R, weighted n 0 R x) ≤ L R^(n+1) := by
  have j := (harmonic hr).1.const_mul (L R^n)
  have e : ∀ᵐ x ∂volume.restrict (Ioc 0 R), ‖weighted n 0 R x‖ ≤ L R^n*(1/(1+x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_of_nonneg (weighted_pos _ _ _ hx.1).le,weighted,rpow_zero,one_mul,
      profile,size,abs_of_pos hx.1,mul_one_div]
    refine (mul_le_of_le_one_left (div_nonneg (pow_nonneg (log_pos x).le _)
      (by linarith [hx.1])) (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))).trans ?_
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (log_pos _).le (L_mono hx.1.le hx.2) _) (by linarith [hx.1])
  have he := j.mono' (weighted_meas _ _ _).aestronglyMeasurable e
  refine ⟨he,(integral_mono_ae he j (e.mono fun x hx => (le_abs_self _).trans hx)).trans ?_⟩
  rw [integral_const_mul,(harmonic hr).2,pow_succ,L,abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by linarith))
    (pow_nonneg (log_nonneg (by linarith)) _)

theorem no_mark_lower {R : ℝ} (hr : 1 ≤ R) (n : ℕ) :
    exp (-1)/(((n:ℝ)+1)*2^(n+1)) * L R^(n+1) ≤
      ∫ x in Ioc 0 R, weighted n 0 R x := by
  have r := zero_lt_one.trans_le hr
  have low : L R/2 ≤ log (1+R) := by
    have t := log_le_log (by positivity : 0 < 2+R)
      (by nlinarith : 2+R ≤ (1+R)^2)
    rw [log_pow] at t
    rw [L,abs_of_pos r]
    norm_num at t
    linarith
  have b := (primitive n r).1.const_mul (exp (-1))
  refine le_trans ?_ (integral_mono_ae b (no_mark_center r n).1 ?_)
  · rw [integral_const_mul,(primitive n r).2]
    have p := pow_le_pow_left₀ (half_pos (log_pos _)).le low (n+1)
    rw [div_pow] at p
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right p (by positivity : 0 ≤ (n:ℝ)+1)) (exp_pos _).le)
    exact le_of_eq (by field_simp)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  refine le_trans ?_ (weight_small hr hx.1 hx.2 0 n)
  rw [rpow_zero,mul_one,J,profile,L,size,abs_of_pos hx.1]
  have h := hx.1
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (log_nonneg (by linarith)) (log_le_log (by positivity) (by linarith)) _)
      (by positivity)) (exp_pos _).le

end UV.Marginal
