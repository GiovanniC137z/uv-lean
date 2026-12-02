import UV.GlobalConvergence

/-! The sharp inverse-moment power bound used before the forest theorem,
including the maximum for arbitrary positive real exponents. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace UV

theorem rpow_mul_exp_neg_sharp {β u : ℝ} (hβ : 0 < β) (hu : 0 ≤ u) :
    u ^ β * Real.exp (-u) ≤ (β / Real.exp 1) ^ β := by
  rcases eq_or_lt_of_le hu with rfl | hu
  · simp only [Real.zero_rpow hβ.ne', zero_mul]
    positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hu hβ)
  rw [Real.log_div hu.ne' hβ.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hβ.le
  have hdiv : β * (u / β - 1) = u - β := by field_simp
  rw [hdiv] at hmul
  rw [Real.rpow_def_of_pos hu, ← Real.exp_add,
    Real.rpow_def_of_pos (div_pos hβ (Real.exp_pos _)),
    Real.log_div hβ.ne' (Real.exp_pos _).ne', Real.log_exp]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem rpow_mul_exp_neg_sharp_equality {β : ℝ} (hβ : 0 < β) :
    β ^ β * Real.exp (-β) = (β / Real.exp 1) ^ β := by
  rw [Real.rpow_def_of_pos hβ, ← Real.exp_add,
    Real.rpow_def_of_pos (div_pos hβ (Real.exp_pos _)),
    Real.log_div hβ.ne' (Real.exp_pos _).ne', Real.log_exp]
  congr 1
  ring

theorem laplace_integrand_inverse_power_bound {β τ z : ℝ}
    (hβ : 0 < β) (hτ : 0 < τ) (hz : 0 < z) :
    Real.exp (-τ * z) ≤ ((β / Real.exp 1) ^ β * z ^ (-β)) * τ ^ (-β) := by
  have hmax := rpow_mul_exp_neg_sharp hβ (mul_pos hτ hz).le
  have hquot : Real.exp (-(τ * z)) ≤ (β / Real.exp 1) ^ β / (τ * z) ^ β :=
    (le_div_iff₀ (Real.rpow_pos_of_pos (mul_pos hτ hz) β)).mpr
      (by simpa only [mul_comm] using hmax)
  have hid : (β / Real.exp 1) ^ β / (τ * z) ^ β =
      ((β / Real.exp 1) ^ β * z ^ (-β)) * τ ^ (-β) := by
    rw [Real.mul_rpow hτ.le hz.le, Real.rpow_neg hτ.le, Real.rpow_neg hz.le,
      div_eq_mul_inv, mul_inv_rev]
    ring
  simpa only [hid, neg_mul] using hquot

/-- The extended-valued statement is valid without any finite-moment premise. -/
theorem positiveLaplace_moment_power_bound (ρ : Measure ℝ) {β z : ℝ}
    (hβ : 0 < β) (hz : 0 < z) :
    positiveLaplace ρ z ≤
      ENNReal.ofReal ((β / Real.exp 1) ^ β * z ^ (-β)) * inverseMoment ρ β := by
  unfold positiveLaplace inverseMoment
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioi
  intro τ hτ
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (β / Real.exp 1) ^ β * z ^ (-β))]
  exact ENNReal.ofReal_le_ofReal (laplace_integrand_inverse_power_bound hβ hτ hz)

/-- The exact real-valued source bound, with the separate no-atom condition
needed to identify the full Laplace mixture with its positive-time part. -/
theorem laplace_moment_power_bound (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0) {β z : ℝ}
    (hβ : 0 < β) (hz : 0 < z) (hM : inverseMoment ρ β < ⊤) :
    laplace ρ z ≤ (β / Real.exp 1) ^ β * (inverseMoment ρ β).toReal * z ^ (-β) := by
  have hb := positiveLaplace_moment_power_bound ρ hβ hz
  have hfin : ENNReal.ofReal ((β / Real.exp 1) ^ β * z ^ (-β)) * inverseMoment ρ β ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM.ne
  have hreal := ENNReal.toReal_mono hfin hb
  rw [positiveLaplace_toReal_eq_laplace ρ hneg hzero hz.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  nlinarith [hreal]

end UV
