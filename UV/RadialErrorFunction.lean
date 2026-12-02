import UV.AdditionalRadialScaling
import UV.GaussianDecomposition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The literal complementary-error-function formula for J. The proof uses
the defining Gaussian tail and integration by parts on actual integrable
functions. It does not use a formal differentiation under an integral. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology

namespace UV

def complementaryErrorFunction (v : ℝ) : ℝ :=
  2 / Real.sqrt Real.pi * ∫ x : ℝ in Ioi v, Real.exp (-(x ^ 2))

def radialLinearGaussianMoment (n : ℕ) (u a : ℝ) : ℝ :=
  ∫ r : ℝ in Ioi 0, r ^ n * Real.exp (-(a * r) - u * r ^ 2)

theorem radialLinearGaussianMoment_integrable (n : ℕ) {u a : ℝ}
    (hu : 0 ≤ u) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-(a * r) - u * r ^ 2)) (Ioi 0) := by
  apply (radial_exponential_nat_moment_integrable ha n).mono'
  · exact (by fun_prop : Continuous (fun r : ℝ =>
      r ^ n * Real.exp (-(a * r) - u * r ^ 2))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := hr
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    nlinarith [mul_nonneg hu (sq_nonneg r)]

theorem radialLinearGaussianMoment_boundary (n : ℕ) {u a : ℝ}
    (hu : 0 ≤ u) (ha : 0 < a) :
    Tendsto (fun r : ℝ => r ^ n * Real.exp (-(a * r) - u * r ^ 2)) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun r : ℝ => r ^ n * Real.exp (-(a * r)))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    gcongr
    nlinarith [mul_nonneg hu (sq_nonneg r)]
  · simpa only [Real.rpow_natCast, neg_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) a ha

theorem radialLinearGaussianMoment_first {u a : ℝ} (hu : 0 ≤ u) (ha : 0 < a) :
    2 * u * radialLinearGaussianMoment 1 u a +
      a * radialLinearGaussianMoment 0 u a = 1 := by
  let E : ℝ → ℝ := fun r => Real.exp (-(a * r) - u * r ^ 2)
  have h0 := radialLinearGaussianMoment_integrable 0 hu ha
  have h1 := radialLinearGaussianMoment_integrable 1 hu ha
  have hd : ∀ r ∈ Ici (0 : ℝ), HasDerivAt E
      ((-2 * u) * (r ^ 1 * E r) - a * (r ^ 0 * E r)) r := by
    intro r _
    have h := (((hasDerivAt_id r).const_mul a).neg.sub
      (((hasDerivAt_id r).pow 2).const_mul u)).exp
    convert h using 1
    dsimp [E]
    ring
  have hi : IntegrableOn (fun r => (-2 * u) * (r ^ 1 * E r) - a * (r ^ 0 * E r))
      (Ioi 0) := (h1.const_mul _).sub (h0.const_mul _)
  have ht : Tendsto E atTop (𝓝 0) := by
    simpa [E] using radialLinearGaussianMoment_boundary 0 hu ha
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht
  rw [integral_sub (h1.const_mul _) (h0.const_mul _), integral_const_mul,
    integral_const_mul] at h
  change (-2 * u) * radialLinearGaussianMoment 1 u a -
      a * radialLinearGaussianMoment 0 u a = 0 - E 0 at h
  simp [E] at h
  linarith

theorem radialLinearGaussianMoment_recurrence (n : ℕ) {u a : ℝ}
    (hu : 0 ≤ u) (ha : 0 < a) :
    2 * u * radialLinearGaussianMoment (n + 2) u a +
      a * radialLinearGaussianMoment (n + 1) u a =
        (n + 1 : ℝ) * radialLinearGaussianMoment n u a := by
  let E : ℝ → ℝ := fun r => Real.exp (-(a * r) - u * r ^ 2)
  have h0 := radialLinearGaussianMoment_integrable n hu ha
  have h1 := radialLinearGaussianMoment_integrable (n + 1) hu ha
  have h2 := radialLinearGaussianMoment_integrable (n + 2) hu ha
  have hd : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun r => r ^ (n + 1) * E r)
      (((n + 1 : ℝ) * (r ^ n * E r) - a * (r ^ (n + 1) * E r)) -
        (2 * u) * (r ^ (n + 2) * E r)) r := by
    intro r _
    have he := (((hasDerivAt_id r).const_mul a).neg.sub
      (((hasDerivAt_id r).pow 2).const_mul u)).exp
    have h := ((hasDerivAt_id r).pow (n + 1)).mul he
    convert h using 1
    dsimp [E]
    simp only [Nat.cast_add, Nat.cast_one, pow_add, pow_one]
    ring
  have hi : IntegrableOn (fun r => ((n + 1 : ℝ) * (r ^ n * E r) -
      a * (r ^ (n + 1) * E r)) - (2 * u) * (r ^ (n + 2) * E r)) (Ioi 0) :=
    ((h0.const_mul _).sub (h1.const_mul _)).sub (h2.const_mul _)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi
    (radialLinearGaussianMoment_boundary (n + 1) hu ha)
  dsimp only [E] at h
  have hspl := integral_sub ((h0.const_mul (n + 1 : ℝ)).sub (h1.const_mul a))
      (h2.const_mul (2 * u))
  simp only [Pi.sub_apply] at hspl
  rw [hspl, integral_sub (h0.const_mul (n + 1 : ℝ)) (h1.const_mul a),
    integral_const_mul, integral_const_mul, integral_const_mul] at h
  change (n + 1 : ℝ) * radialLinearGaussianMoment n u a -
      a * radialLinearGaussianMoment (n + 1) u a -
        (2 * u) * radialLinearGaussianMoment (n + 2) u a =
          0 - (0 : ℝ) ^ (n + 1) * E 0 at h
  simp at h
  linarith

theorem radialLinearGaussianMoment_zero_erfc {u : ℝ} (hu : 0 < u) (a : ℝ) :
    radialLinearGaussianMoment 0 u a =
      Real.sqrt Real.pi / (2 * Real.sqrt u) *
        Real.exp ((a / (2 * Real.sqrt u)) ^ 2) *
          complementaryErrorFunction (a / (2 * Real.sqrt u)) := by
  let v := a / (2 * Real.sqrt u)
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have hp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hpoint : (fun r : ℝ => r ^ 0 * Real.exp (-(a * r) - u * r ^ 2)) =
      (fun r : ℝ => Real.exp (v ^ 2) * Real.exp (-(v + Real.sqrt u * r) ^ 2)) := by
    funext r
    rw [pow_zero, one_mul, ← Real.exp_add]
    congr 1
    dsimp [v]
    generalize hq : Real.sqrt u = q at *
    rw [← hsq]
    field_simp [hs.ne']
    ring
  have hshift : (∫ x : ℝ in Ioi 0, Real.exp (-(v + x) ^ 2)) =
      ∫ x : ℝ in Ioi v, Real.exp (-(x ^ 2)) := by
    rw [← gaussian_shifted_positive_measure v,
      integral_map (by fun_prop) (by fun_prop)]
  unfold radialLinearGaussianMoment
  rw [hpoint, integral_const_mul, integral_comp_mul_left_Ioi
      (fun x : ℝ => Real.exp (-(v + x) ^ 2)) 0 hs,
    mul_zero, smul_eq_mul, hshift]
  dsimp [complementaryErrorFunction, v]
  field_simp

/-- Exact erfc evaluation of the original defining radial integral. -/
theorem radialEndpointIntegral_erfc {u a : ℝ} (hu : 0 < u) (ha : 0 < a) :
    radialEndpointIntegral u a =
      (1 + (a / (2 * Real.sqrt u)) ^ 2 - Real.sqrt Real.pi *
        (a / (2 * Real.sqrt u)) * ((a / (2 * Real.sqrt u)) ^ 2 + 3 / 2) *
        Real.exp ((a / (2 * Real.sqrt u)) ^ 2) *
        complementaryErrorFunction (a / (2 * Real.sqrt u))) / (2 * u ^ 2) := by
  have h1 := radialLinearGaussianMoment_first hu.le ha
  have h2 := radialLinearGaussianMoment_recurrence 0 hu.le ha
  have h3 := radialLinearGaussianMoment_recurrence 1 hu.le ha
  norm_num only [Nat.cast_ofNat, zero_add, add_zero] at h2 h3
  have hrel : 8 * u ^ 3 * radialLinearGaussianMoment 3 u a =
      4 * u + a ^ 2 - a * (6 * u + a ^ 2) * radialLinearGaussianMoment 0 u a := by
    linear_combination (4 * u + a ^ 2) * h1 - (2 * u * a) * h2 + (4 * u ^ 2) * h3
  have hj : radialLinearGaussianMoment 3 u a =
      (4 * u + a ^ 2 - a * (6 * u + a ^ 2) * radialLinearGaussianMoment 0 u a) /
        (8 * u ^ 3) := by
    apply (eq_div_iff (by positivity : (8 : ℝ) * u ^ 3 ≠ 0)).2
    linarith
  change radialLinearGaussianMoment 3 u a = _
  rw [hj, radialLinearGaussianMoment_zero_erfc hu]
  set q := Real.sqrt u
  have hs : q ≠ 0 := (Real.sqrt_pos.2 hu).ne'
  have hsq : q ^ 2 = u := Real.sq_sqrt hu.le
  rw [← hsq]
  field_simp [hs]
  ring

end UV
