import UV.ExponentialIntegral
import UV.GaussianDecomposition
import UV.DepthAsymptotics

/-! The exact zero-momentum Gaussian bubble, with its original four-dimensional
normalization and the defining positive exponential integral E₁. -/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology

namespace UV

theorem exponential_shifted_denominator_integrable {b c : ℝ}
    (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    IntegrableOn (fun u : ℝ => Real.exp (-b * u) / (u + c) ^ n) (Ioi 0) := by
  apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).div_const (c ^ n)).mono'
  · exact (by fun_prop : Measurable (fun u : ℝ =>
      Real.exp (-b * u) / (u + c) ^ n)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    rw [Real.norm_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity)
    exact pow_le_pow_left₀ hc.le (by linarith) n

theorem exponential_shifted_first_integral {b c : ℝ} (hb : 0 < b) (_hc : 0 < c) :
    (∫ u : ℝ in Ioi 0, Real.exp (-b * u) / (u + c)) =
      Real.exp (b * c) * exponentialIntegral (b * c) := by
  have hd := integral_comp_mul_left_Ioi
    (fun v : ℝ => Real.exp (-v) / v) c hb
  simp only [smul_eq_mul] at hd
  have he : (fun x : ℝ => Real.exp (-(b * x)) / (b * x)) =
      (fun x : ℝ => b⁻¹ * (Real.exp (-b * x) / x)) := by
    funext x
    ring
  rw [he, integral_const_mul] at hd
  have htail : (∫ x : ℝ in Ioi c, Real.exp (-b * x) / x) =
      exponentialIntegral (b * c) := by
    exact (mul_left_cancel₀ (inv_ne_zero hb.ne')) hd
  have hshift : (∫ x : ℝ in Ioi 0, Real.exp (-b * (c + x)) / (c + x)) =
      ∫ x : ℝ in Ioi c, Real.exp (-b * x) / x := by
    rw [← gaussian_shifted_positive_measure c,
      integral_map (by fun_prop)
        (by apply Measurable.aestronglyMeasurable; fun_prop)]
  have heq : (fun x : ℝ => Real.exp (-b * x) / (x + c)) =
      (fun x : ℝ => Real.exp (b * c) * (Real.exp (-b * (c + x)) / (c + x))) := by
    funext x
    rw [← mul_div_assoc, ← Real.exp_add]
    congr 1
    · congr 1
      ring
    · ring
  rw [heq, integral_const_mul, hshift, htail]

theorem exponential_shifted_denominator_boundary {b c : ℝ}
    (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun u : ℝ => Real.exp (-b * u) / (u + c)) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun u : ℝ => Real.exp (-b * u) / c)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact div_le_div_of_nonneg_left (Real.exp_nonneg _) hc (by linarith)
  · have h := (Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hb)).mpr tendsto_id)).div_const c
    simpa using h

theorem exponential_shifted_second_integral {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (∫ u : ℝ in Ioi 0, Real.exp (-b * u) / (u + c) ^ 2) =
      1 / c - b * (∫ u : ℝ in Ioi 0, Real.exp (-b * u) / (u + c)) := by
  have hi1 : IntegrableOn (fun u : ℝ => Real.exp (-b * u) / (u + c)) (Ioi 0) := by
    simpa using exponential_shifted_denominator_integrable hb hc 1
  have hi2 := exponential_shifted_denominator_integrable hb hc 2
  have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivAt
      (fun u : ℝ => Real.exp (-b * u) / (u + c))
      (-b * (Real.exp (-b * u) / (u + c)) - Real.exp (-b * u) / (u + c) ^ 2) u := by
    intro u hu
    have hn : u + c ≠ 0 := (add_pos_of_nonneg_of_pos hu hc).ne'
    have h := (((hasDerivAt_id u).const_mul (-b)).exp).div
      ((hasDerivAt_id u).add_const c) hn
    simp only [id_eq] at h
    convert h using 1
    field_simp
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    ((hi1.const_mul (-b)).sub hi2) (exponential_shifted_denominator_boundary hb hc)
  rw [integral_sub (hi1.const_mul (-b)) hi2, integral_const_mul] at h
  simp only [mul_zero, Real.exp_zero, zero_add, zero_sub] at h
  linarith

theorem gaussian_radial_zero_integral {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (∫ u : ℝ in Ioi 0, u * Real.exp (-b * u) / (u + c) ^ 2) =
      (1 + b * c) * Real.exp (b * c) * exponentialIntegral (b * c) - 1 := by
  have hi1 : IntegrableOn (fun u : ℝ => Real.exp (-b * u) / (u + c)) (Ioi 0) := by
    simpa using exponential_shifted_denominator_integrable hb hc 1
  have hi2 := exponential_shifted_denominator_integrable hb hc 2
  have heq : ∀ u ∈ Ioi (0 : ℝ),
      u * Real.exp (-b * u) / (u + c) ^ 2 =
      Real.exp (-b * u) / (u + c) - c * (Real.exp (-b * u) / (u + c) ^ 2) := by
    intro u hu
    have hn : u + c ≠ 0 := (add_pos (show 0 < u from hu) hc).ne'
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_sub hi1 (hi2.const_mul c), integral_const_mul,
    exponential_shifted_second_integral hb hc,
    exponential_shifted_first_integral hb hc]
  field_simp
  ring

theorem gaussianBubbleEuclidean_zero_radial (t m : ℝ) :
    gaussianBubbleEuclidean t m 0 = (16 * Real.pi ^ 2)⁻¹ *
      ∫ u : ℝ in Ioi 0, u * Real.exp (-(2 * t) * u) / (u + m ^ 2) ^ 2 := by
  have heq : (fun q : ScalarMomentum =>
      (Real.exp (-t * ‖q‖ ^ 2) / (‖q‖ ^ 2 + m ^ 2)) *
        (Real.exp (-t * ‖q + 0‖ ^ 2) / (‖q + 0‖ ^ 2 + m ^ 2))) =
      (fun q : ScalarMomentum => Real.exp (-(2 * t) * ‖q‖ ^ 2) /
        (‖q‖ ^ 2 + m ^ 2) ^ 2) := by
    funext q
    simp only [add_zero]
    rw [div_mul_div_comm, ← Real.exp_add]
    congr 1 <;> ring
  unfold gaussianBubbleEuclidean
  rw [heq, fourier_radial_integral
    (fun r : ℝ => Real.exp (-(2 * t) * r ^ 2) / (r ^ 2 + m ^ 2) ^ 2)]
  have hd := integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ => u * Real.exp (-(2 * t) * u) / (u + m ^ 2) ^ 2)
    (by norm_num : (0 : ℝ) < 2)
  norm_num only [Real.rpow_two, Real.rpow_one, smul_eq_mul] at hd
  have hi : (∫ r : ℝ in Ioi 0, r ^ 3 *
      (Real.exp (-(2 * t) * r ^ 2) / (r ^ 2 + m ^ 2) ^ 2)) =
      (1 / 2 : ℝ) * ∫ u : ℝ in Ioi 0,
        u * Real.exp (-(2 * t) * u) / (u + m ^ 2) ^ 2 := by
    have hp : (fun x : ℝ => 2 * x * (x ^ 2 * Real.exp (-(2 * t) * x ^ 2) /
        (x ^ 2 + m ^ 2) ^ 2)) =
        (fun x : ℝ => 2 * (x ^ 3 * (Real.exp (-(2 * t) * x ^ 2) /
          (x ^ 2 + m ^ 2) ^ 2))) := by funext x; ring
    rw [hp, integral_const_mul] at hd
    linarith
  rw [hi]
  ring

/-- The source formula eq:gaussian-zero for the actual original loop. -/
theorem gaussianBubbleEuclidean_zero_closed {t m : ℝ} (ht : 0 < t) (hm : 0 < m) :
    gaussianBubbleEuclidean t m 0 =
      ((1 + 2 * t * m ^ 2) * Real.exp (2 * t * m ^ 2) *
        exponentialIntegral (2 * t * m ^ 2) - 1) / (16 * Real.pi ^ 2) := by
  rw [gaussianBubbleEuclidean_zero_radial,
    gaussian_radial_zero_integral (by positivity : 0 < 2 * t) (sq_pos_of_pos hm)]
  ring

end UV
