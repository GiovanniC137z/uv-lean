import UV.MarginalPositiveUpper

/-! The interval [R/2,R] supplies the lower bound for a positive mark. -/
noncomputable section
open Real Set MeasureTheory
namespace UV.Marginal

def lower (n : ℕ) (m : ℝ) := exp (-1)/(4*(2:ℝ)^m*2^n)

theorem lower_pos (n : ℕ) (m : ℝ) : 0 < lower n m := by unfold lower;positivity

theorem size_lower {R x : ℝ} (h : R/2 ≤ x) (hr : 0 < R) : L R/2 ≤ L x := by
  have hx := (half_pos hr).trans_le h
  have e := log_le_log (by positivity : 0 < 2+R)
    (by linarith : 2+R ≤ 2*(2+x))
  rw [log_mul (by norm_num) (by positivity)] at e
  rw [L,L,abs_of_pos hr,abs_of_pos hx]
  linarith [log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2 ≤ 2+x)]

theorem positive_lower {m R : ℝ} (hm : 0 < m) (hr : 1 ≤ R) (n : ℕ) :
    lower n m * (R^m * L R^n) ≤ ∫ x in Ioi (0:ℝ), weighted n m R x := by
  have r := zero_lt_one.trans_le hr
  let J := Ioc (R/2) R
  let A := exp (-1)*(R/2)^m *((L R/2)^n/(2*R))
  have he : (∫ _ in J, A) = lower n m * (R^m * L R^n) := by
    unfold J A lower
    rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith),div_rpow r.le (by norm_num),div_pow]
    field_simp
    ring
  have i := (positive_upper hm r n).1
  have j : J ⊆ Ioi (0:ℝ) := fun _ h => (half_pos r).trans h.1
  rw [←he]
  refine le_trans ?_ (setIntegral_mono_set i
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => (weighted_pos n m R hx).le)
    (Filter.Eventually.of_forall j))
  refine integral_mono_ae (integrableOn_const (by simp [J])) (i.mono_set j) ?_
  filter_upwards [ae_restrict_mem (s:=J) measurableSet_Ioc] with x hx
  have h : 0 < x := j hx
  have e : size x ≤ 2*R := by rw [size,abs_of_pos h];linarith [hx.2]
  have a := log_pos R
  have b := size_pos x
  refine le_trans ?_ (weight_small hr h hx.2 m n)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_rpow (half_pos r).le hx.1.le hm.le)
    (exp_pos _).le) (div_le_div₀ (pow_nonneg (log_pos _).le _)
      (pow_le_pow_left₀ (half_pos a).le (size_lower hx.1.le r) _) b e) (by positivity)
    (by positivity)

end UV.Marginal
