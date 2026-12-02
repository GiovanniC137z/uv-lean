import UV.WardDerivativeIntegration
import UV.GaussianZeroEvaluation

/-! The exact Gaussian Ward coefficient, including its original
four-dimensional normalization and the defining positive E1 integral. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace UV

def wardGaussianProfile (t u : ℝ) : ℝ := exp (-t * u)

theorem wardGaussianProfile_square (t u : ℝ) :
    wardGaussianProfile t u ^ 2 = exp (-(2 * t) * u) := by
  unfold wardGaussianProfile
  rw [pow_two, ← exp_add]
  congr 1
  ring

theorem wardGaussianProfile_hasDerivAt (t u : ℝ) :
    HasDerivAt (wardGaussianProfile t) (-t * wardGaussianProfile t u) u := by
  unfold wardGaussianProfile
  have h := ((hasDerivAt_id u).const_mul (-t)).exp
  simpa only [id_eq, mul_one, mul_comm] using h

theorem wardGaussianProfile_square_integrable {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u => wardGaussianProfile t u ^ 2) (Ioi 0) := by
  simp_rw [wardGaussianProfile_square]
  exact integrableOn_exp_mul_Ioi (by linarith) 0

theorem wardLaplaceKernel_dirac_nonnegative (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    wardLaplaceKernel (Measure.dirac t) 1 u = wardGaussianProfile t u := by
  rw [wardLaplaceKernel_eq _ _ hu]
  simp [laplace, wardGaussianProfile]

theorem wardLaplaceKernel_dirac_derivative {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    deriv (wardLaplaceKernel (Measure.dirac t) 1) u = -t * wardGaussianProfile t u := by
  have hp : ∀ᵐ τ ∂Measure.dirac t, 0 ≤ τ := by simpa using ht.le
  rw [(wardLaplaceKernel_hasDerivAt (Measure.dirac t) hp (by norm_num) hu).deriv]
  simp only [one_pow, one_mul, integral_dirac, mul_one, wardGaussianProfile, neg_mul]

theorem wardGaussianProfile_kappa_radial {t : ℝ} (ht : 0 < t) (m e : ℝ) :
    qedKappa (wardGaussianProfile t) m e =
      e ^ 2 * t / (4 * π ^ 2) * ∫ u in Ioi 0, u ^ 2 * exp (-(2 * t) * u) / (u + m ^ 2) := by
  have hp : ∀ᵐ τ ∂Measure.dirac t, 0 ≤ τ := by simpa using ht.le
  have hi : IntegrableOn (fun u => wardLaplaceKernel (Measure.dirac t) 1 u ^ 2) (Ioi 0) :=
    (wardGaussianProfile_square_integrable ht).congr_fun
      (fun u hu => by rw [wardLaplaceKernel_dirac_nonnegative t hu.le]) measurableSet_Ioi
  have hk : qedKappa (wardGaussianProfile t) m e =
      qedKappa (wardLaplaceKernel (Measure.dirac t) 1) m e := by
    unfold qedKappa
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp only
    rw [wardLaplaceKernel_dirac_nonnegative t hu.le]
  rw [hk, qedKappa_laplace_derivative_formula (Measure.dirac t) hp (by norm_num) m e hi]
  have he : (∫ u in Ioi 0, u ^ 2 * wardLaplaceKernel (Measure.dirac t) 1 u *
      deriv (wardLaplaceKernel (Measure.dirac t) 1) u / (u + m ^ 2)) =
      -t * ∫ u in Ioi 0, u ^ 2 * exp (-(2 * t) * u) / (u + m ^ 2) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp only
    rw [wardLaplaceKernel_dirac_nonnegative t hu.le, wardLaplaceKernel_dirac_derivative ht hu,
      ← wardGaussianProfile_square]
    ring
  rw [he]
  ring

theorem gaussian_ward_radial_moment_integrable {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) :
    IntegrableOn (fun u : ℝ => u ^ 2 * exp (-b * u) / (u + c)) (Ioi 0) := by
  have hi : IntegrableOn (fun u : ℝ => u * exp (-b * u)) (Ioi 0) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1) (s := 1) (b := b) (by norm_num) le_rfl hb
  apply hi.mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [Real.norm_of_nonneg (by positivity)]
  apply (div_le_iff₀ (by positivity : 0 < u + c)).mpr
  nlinarith [mul_nonneg hc (mul_nonneg hu0.le (exp_nonneg (-b * u)))]

theorem exponential_first_moment_integral {b : ℝ} (hb : 0 < b) :
    (∫ u : ℝ in Ioi 0, u * exp (-b * u)) = 1 / b ^ 2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1) (b := b)
    (by norm_num) (by norm_num) hb
  norm_num [Real.Gamma_nat_eq_factorial, Real.rpow_neg, Real.rpow_two] at h
  simpa only [neg_mul, one_div] using h

theorem gaussian_ward_radial_moment_closed {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (∫ u : ℝ in Ioi 0, u ^ 2 * exp (-b * u) / (u + c)) =
      1 / b ^ 2 - c / b + c ^ 2 * exp (b * c) * exponentialIntegral (b * c) := by
  have hi : IntegrableOn (fun u : ℝ => u * exp (-b * u)) (Ioi 0) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1) (s := 1) (b := b) (by norm_num) le_rfl hb
  have hi0 := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0
  have hi1 : IntegrableOn (fun u : ℝ => exp (-b * u) / (u + c)) (Ioi 0) := by
    simpa only [pow_one] using exponential_shifted_denominator_integrable hb hc 1
  have he : ∀ u ∈ Ioi (0 : ℝ), u ^ 2 * exp (-b * u) / (u + c) =
      (u * exp (-b * u) - c * exp (-b * u)) + c ^ 2 * (exp (-b * u) / (u + c)) := by
    intro u hu
    have hd : u + c ≠ 0 := ne_of_gt (add_pos hu hc)
    field_simp
    ring
  have hadd := integral_add (hi.sub (hi0.const_mul c)) (hi1.const_mul (c ^ 2))
  simp only [Pi.sub_apply] at hadd
  rw [setIntegral_congr_fun measurableSet_Ioi he, hadd,
    integral_sub hi (hi0.const_mul c), integral_const_mul, integral_const_mul,
    exponential_first_moment_integral hb, integral_exp_mul_Ioi (neg_lt_zero.mpr hb),
    exponential_shifted_first_integral hb hc]
  simp only [mul_zero, exp_zero]
  ring

/-- The literal E1 closed form of eq:gaussian-Ward-coefficient. -/
theorem gaussian_Ward_coefficient_closed {t m : ℝ} (ht : 0 < t) (hm : 0 < m) (e : ℝ) :
    qedKappa (wardGaussianProfile t) m e =
      e ^ 2 / (16 * π ^ 2 * t) *
        (1 - 2 * t * m ^ 2 + (2 * t * m ^ 2) ^ 2 * exp (2 * t * m ^ 2) *
          exponentialIntegral (2 * t * m ^ 2)) := by
  rw [wardGaussianProfile_kappa_radial ht m e,
    gaussian_ward_radial_moment_closed (by positivity) (sq_pos_of_pos hm)]
  field_simp
  ring

theorem gaussian_Ward_coefficient_pos {t : ℝ} (ht : 0 < t) (m : ℝ) {e : ℝ} (he : e ≠ 0) :
    0 < qedKappa (wardGaussianProfile t) m e := by
  exact qedKappa_pos (by unfold wardGaussianProfile; fun_prop)
    (wardGaussianProfile_square_integrable ht) (fun u _ => exp_pos _) m he

theorem gaussian_Ward_zero_tensor {t : ℝ} (ht : 0 < t) (m e : ℝ) (μ ν : Fin 4) :
    bareWardPolarization (wardGaussianProfile t) m e 0 μ ν =
      (qedKappa (wardGaussianProfile t) m e : ℂ) * (if μ = ν then 1 else 0) :=
  bareWardPolarization_zero (by unfold wardGaussianProfile; fun_prop)
    (wardGaussianProfile_square_integrable ht) m e μ ν

end UV
