import UV.RadialErrorFunction

/-! Finite Gaussian-weighted Taylor bounds, suitable for certified numerical
evaluation of J away from the small-u asymptotic regime. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology BigOperators

namespace UV

def radialGaussianMoment (n : ℕ) (u : ℝ) : ℝ :=
  ∫ r : ℝ in Ioi 0, r ^ n * Real.exp (-u * r ^ 2)

theorem radialGaussianMoment_integrable (n : ℕ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-u * r ^ 2)) (Ioi 0) := by
  simpa only [Real.rpow_natCast] using integrableOn_rpow_mul_exp_neg_mul_sq hu
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : -1 < (n : ℝ))

theorem radialGaussianMoment_boundary (n : ℕ) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun r : ℝ => r ^ n * Real.exp (-u * r ^ 2)) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun r : ℝ => r ^ n * Real.exp (-u * r))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr' : 0 ≤ r := by linarith
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr' : 0 ≤ r := by linarith
    have hsq : r ≤ r ^ 2 := by nlinarith
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr' n)
    exact Real.exp_le_exp.mpr (by nlinarith)
  · simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) u hu

theorem radialGaussianMoment_zero (u : ℝ) :
    radialGaussianMoment 0 u = Real.sqrt (Real.pi / u) / 2 := by
  simpa only [radialGaussianMoment, pow_zero, one_mul] using integral_gaussian_Ioi u

theorem radialGaussianMoment_one {u : ℝ} (hu : 0 < u) :
    radialGaussianMoment 1 u = (2 * u)⁻¹ := by
  have h := integral_rpow_mul_exp_neg_mul_rpow
    (p := 2) (q := 1) (b := u) (by norm_num) (by norm_num) hu
  norm_num [Real.rpow_neg hu.le, Real.Gamma_one] at h
  simpa [radialGaussianMoment, div_eq_mul_inv, mul_comm] using h

theorem radialGaussianMoment_succ_succ (n : ℕ) {u : ℝ} (hu : 0 < u) :
    radialGaussianMoment (n + 2) u =
      (n + 1 : ℝ) / (2 * u) * radialGaussianMoment n u := by
  have h0 := radialGaussianMoment_integrable n hu
  have h2 := radialGaussianMoment_integrable (n + 2) hu
  have hd : ∀ r ∈ Ici (0 : ℝ), HasDerivAt
      (fun r : ℝ => r ^ (n + 1) * Real.exp (-u * r ^ 2))
      ((n + 1 : ℝ) * (r ^ n * Real.exp (-u * r ^ 2)) -
        (2 * u) * (r ^ (n + 2) * Real.exp (-u * r ^ 2))) r := by
    intro r _
    have h := ((hasDerivAt_id r).pow (n + 1)).mul
      ((((hasDerivAt_id r).pow 2).const_mul (-u)).exp)
    dsimp only [id_eq, Pi.pow_apply, Pi.mul_apply] at h
    convert h using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_add, pow_one]
    ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    ((h0.const_mul (n + 1 : ℝ)).sub (h2.const_mul (2 * u)))
    (radialGaussianMoment_boundary (n + 1) hu)
  rw [integral_sub (h0.const_mul (n + 1 : ℝ)) (h2.const_mul (2 * u)),
    integral_const_mul, integral_const_mul] at h
  change (n + 1 : ℝ) * radialGaussianMoment n u -
    (2 * u) * radialGaussianMoment (n + 2) u =
      0 - (0 : ℝ) ^ (n + 1) * Real.exp (-u * 0 ^ 2) at h
  simp only [zero_pow (Nat.succ_ne_zero n), zero_mul, sub_zero] at h
  have : radialGaussianMoment (n + 2) u =
      ((n + 1 : ℝ) * radialGaussianMoment n u) / (2 * u) := by
    apply (eq_div_iff (by positivity : (2 : ℝ) * u ≠ 0)).2
    linarith
  rw [this]
  ring

def radialGaussianTaylor (N : ℕ) (u a : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1),
    (-a) ^ n / (n.factorial : ℝ) * radialGaussianMoment (n + 3) u

theorem radialGaussianTaylor_integral {u : ℝ} (hu : 0 < u) (a : ℝ) (N : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ 3 * Real.exp (-u * r ^ 2) *
      ∑ n ∈ Finset.range (N + 1), (-(a * r)) ^ n / (n.factorial : ℝ)) (Ioi 0) ∧
      (∫ r : ℝ in Ioi 0, r ^ 3 * Real.exp (-u * r ^ 2) *
        ∑ n ∈ Finset.range (N + 1), (-(a * r)) ^ n / (n.factorial : ℝ)) =
          radialGaussianTaylor N u a := by
  have hterm (r : ℝ) (n : ℕ) :
      r ^ 3 * Real.exp (-u * r ^ 2) * ((-(a * r)) ^ n / (n.factorial : ℝ)) =
        ((-a) ^ n / (n.factorial : ℝ)) *
          (r ^ (n + 3) * Real.exp (-u * r ^ 2)) := by
    rw [show -(a * r) = (-a) * r by ring, mul_pow, pow_add]
    ring
  have he : (fun r : ℝ => r ^ 3 * Real.exp (-u * r ^ 2) *
      ∑ n ∈ Finset.range (N + 1), (-(a * r)) ^ n / (n.factorial : ℝ)) =
      (fun r => ∑ n ∈ Finset.range (N + 1),
        ((-a) ^ n / (n.factorial : ℝ)) *
          (r ^ (n + 3) * Real.exp (-u * r ^ 2))) := by
    funext r
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun n _ => hterm r n)
  have hi (n : ℕ) : IntegrableOn (fun r : ℝ =>
      ((-a) ^ n / (n.factorial : ℝ)) *
        (r ^ (n + 3) * Real.exp (-u * r ^ 2))) (Ioi 0) :=
    (radialGaussianMoment_integrable (n + 3) hu).const_mul _
  rw [he]
  refine ⟨integrable_finset_sum _ (fun n _ => hi n), ?_⟩
  rw [integral_finset_sum _ (fun n _ => hi n)]
  unfold radialGaussianTaylor
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_const_mul]
  rfl

theorem radialGaussianTaylor_signed_bound {u a : ℝ}
    (hu : 0 < u) (ha : 0 ≤ a) (N : ℕ) :
    0 ≤ (-1 : ℝ) ^ (N + 1) *
      (radialEndpointIntegral u a - radialGaussianTaylor N u a) := by
  have hJ : IntegrableOn (fun r : ℝ => r ^ 3 * Real.exp (-(a * r) - u * r ^ 2))
      (Ioi 0) := by
    apply (radialGaussianMoment_integrable 3 hu).mono'
    · exact (by fun_prop : Continuous (fun r : ℝ =>
        r ^ 3 * Real.exp (-(a * r) - u * r ^ 2))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr' : 0 < r := hr
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      nlinarith
  obtain ⟨hT, hTeq⟩ := radialGaussianTaylor_integral hu a N
  have hpoint : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0),
      0 ≤ (-1 : ℝ) ^ (N + 1) *
        (r ^ 3 * Real.exp (-(a * r) - u * r ^ 2) -
          r ^ 3 * Real.exp (-u * r ^ 2) *
            ∑ n ∈ Finset.range (N + 1), (-(a * r)) ^ n / (n.factorial : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := hr
    have h := (exp_neg_signed_taylor_remainder (mul_nonneg ha hr'.le) N).1
    have hw : 0 ≤ r ^ 3 * Real.exp (-u * r ^ 2) := by positivity
    have hh := mul_nonneg hw h
    have he : Real.exp (-(a * r) - u * r ^ 2) =
        Real.exp (-u * r ^ 2) * Real.exp (-(a * r)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    convert hh using 1
    ring
  have h := integral_nonneg_of_ae hpoint
  rw [integral_const_mul, integral_sub hJ hT, hTeq] at h
  exact h

end UV
