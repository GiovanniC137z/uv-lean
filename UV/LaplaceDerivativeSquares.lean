import UV.WidthExponentialFubini

/-! The radial squared-derivative identities for a genuine positive
Laplace transform. Every exchange below is justified by an L1 theorem. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace UV

theorem positive_laplace_moment_square_pair {σ : Measure ℝ} [SFinite σ] (n : ℕ) (u : ℝ) :
    positiveRealMoment σ n u ^ 2 =
      ∫ p : ℝ × ℝ, (p.1 * p.2) ^ n * exp (-(p.1 + p.2) * u) ∂σ.prod σ := by
  unfold positiveRealMoment
  rw [pow_two, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [mul_pow, show -(p.1 + p.2) * u = -p.1 * u + -p.2 * u by ring, exp_add]
  ring

theorem positive_laplace_first_square_density {σ : Measure ℝ} [SFinite σ] (u : ℝ) :
    u ^ 2 * positiveRealMoment σ 1 u ^ 2 =
      ∫ p, widthExponentialMonomial 2 (fun p => p.1 * p.2) p u ∂σ.prod σ := by
  rw [positive_laplace_moment_square_pair, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [widthExponentialMonomial, pow_one]
  ring

theorem positive_laplace_first_square_integrable {σ : Measure ℝ} [SFinite σ]
    (hp : ∀ᵐ w ∂σ, 0 < w) (hi : Integrable (scalarWidthPairMoment 1) (σ.prod σ)) :
    IntegrableOn (fun u => u ^ 2 * positiveRealMoment σ 1 u ^ 2) (Ioi 0) := by
  have hr : Integrable (fun p : ℝ × ℝ => p.1 * p.2 / (p.1 + p.2) ^ (2 + 1)) (σ.prod σ) := by
    unfold scalarWidthPairMoment at hi
    simpa only [pow_one] using hi
  have h0 : ∀ᵐ p ∂σ.prod σ, 0 ≤ p.1 * p.2 := by
    filter_upwards [positive_width_pair_ae hp] with p hp'
    exact mul_nonneg hp'.1.le hp'.2.le
  have hj := widthExponentialMonomial_joint_integrable hp 2 (by fun_prop) h0 hr
  apply hj.integral_prod_right.congr
  filter_upwards with u
  exact (positive_laplace_first_square_density u).symm

theorem positive_laplace_first_square_integral {σ : Measure ℝ} [SFinite σ]
    (hp : ∀ᵐ w ∂σ, 0 < w) (hi : Integrable (scalarWidthPairMoment 1) (σ.prod σ)) :
    (∫ u in Ioi 0, u ^ 2 * positiveRealMoment σ 1 u ^ 2) =
      2 * ∫ p, scalarWidthPairMoment 1 p ∂σ.prod σ := by
  have hr : Integrable (fun p : ℝ × ℝ => p.1 * p.2 / (p.1 + p.2) ^ (2 + 1)) (σ.prod σ) := by
    unfold scalarWidthPairMoment at hi
    simpa only [pow_one] using hi
  have h0 : ∀ᵐ p ∂σ.prod σ, 0 ≤ p.1 * p.2 := by
    filter_upwards [positive_width_pair_ae hp] with p hp'
    exact mul_nonneg hp'.1.le hp'.2.le
  simp_rw [positive_laplace_first_square_density]
  simpa only [Nat.factorial, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_one,
    scalarWidthPairMoment, pow_one] using
    widthExponentialMonomial_fubini hp 2 (by fun_prop) h0 hr

def widthLaguerrePair (p : ℝ × ℝ) (u : ℝ) : ℝ :=
  u * (p.1 * p.2) * (u * p.1 - 2) * (u * p.2 - 2) * exp (-(p.1 + p.2) * u)

theorem widthLaguerrePair_expand (p : ℝ × ℝ) (u : ℝ) :
    widthLaguerrePair p u =
      widthExponentialMonomial 3 (fun p => (p.1 * p.2) ^ 2) p u -
      2 * widthExponentialMonomial 2 (fun p => p.1 * p.2 * (p.1 + p.2)) p u +
      4 * widthExponentialMonomial 1 (fun p => p.1 * p.2) p u := by
  unfold widthLaguerrePair widthExponentialMonomial
  ring

theorem widthLaguerrePair_joint_integrable {σ : Measure ℝ} [IsFiniteMeasure σ]
    (hp : ∀ᵐ w ∂σ, 0 < w) (hi : Integrable (scalarWidthPairMoment 2) (σ.prod σ)) :
    Integrable (fun z : (ℝ × ℝ) × ℝ => widthLaguerrePair z.1 z.2)
      ((σ.prod σ).prod (volume.restrict (Ioi 0))) := by
  have hA : Integrable (fun p : ℝ × ℝ => (p.1 * p.2) ^ 2 / (p.1 + p.2) ^ (3 + 1)) (σ.prod σ) := hi
  have hB := width_pair_summed_ratio_integrable hp
  have hC := width_pair_ratio_integrable hp
  have h0B : ∀ᵐ p ∂σ.prod σ, 0 ≤ p.1 * p.2 * (p.1 + p.2) := by
    filter_upwards [positive_width_pair_ae hp] with p hp'
    exact mul_nonneg (mul_nonneg hp'.1.le hp'.2.le) (add_nonneg hp'.1.le hp'.2.le)
  have h0C : ∀ᵐ p ∂σ.prod σ, 0 ≤ p.1 * p.2 := by
    filter_upwards [positive_width_pair_ae hp] with p hp'
    exact mul_nonneg hp'.1.le hp'.2.le
  have h1 := widthExponentialMonomial_joint_integrable hp 3 (by fun_prop)
    (Eventually.of_forall fun p => sq_nonneg (p.1 * p.2)) hA
  have h2 := widthExponentialMonomial_joint_integrable hp 2 (by fun_prop) h0B hB
  have h3 := widthExponentialMonomial_joint_integrable hp 1 (by fun_prop) h0C hC
  convert (h1.sub (h2.const_mul 2)).add (h3.const_mul 4) using 1
  funext z
  exact widthLaguerrePair_expand z.1 z.2

theorem widthLaguerrePair_fiber_integral {p : ℝ × ℝ} (hp : 0 < p.1 + p.2) :
    (∫ u in Ioi 0, widthLaguerrePair p u) = 6 * scalarWidthPairMoment 2 p := by
  have h1 := widthExponentialMonomial_fiber_integrable 3 (fun p => (p.1 * p.2) ^ 2) hp
  have h2 := widthExponentialMonomial_fiber_integrable 2 (fun p => p.1 * p.2 * (p.1 + p.2)) hp
  have h3 := widthExponentialMonomial_fiber_integrable 1 (fun p => p.1 * p.2) hp
  simp_rw [widthLaguerrePair_expand]
  have hadd := integral_add (h1.sub (h2.const_mul 2)) (h3.const_mul 4)
  simp only [Pi.sub_apply] at hadd
  rw [hadd,
    integral_sub h1 (h2.const_mul 2), integral_const_mul, integral_const_mul,
    widthExponentialMonomial_fiber_integral 3 _ hp,
    widthExponentialMonomial_fiber_integral 2 _ hp,
    widthExponentialMonomial_fiber_integral 1 _ hp]
  norm_num [scalarWidthPairMoment]
  field_simp [hp.ne']
  ring

theorem positive_laplace_laguerre_square_density {σ : Measure ℝ} [SFinite σ] (u : ℝ)
    (h1 : Integrable (fun w : ℝ => w * exp (-w * u)) σ)
    (h2 : Integrable (fun w : ℝ => w ^ 2 * exp (-w * u)) σ) :
    u * (-2 * positiveRealMoment σ 1 u + u * positiveRealMoment σ 2 u) ^ 2 =
      ∫ p, widthLaguerrePair p u ∂σ.prod σ := by
  have he : (∫ w, w * (u * w - 2) * exp (-w * u) ∂σ) =
      -2 * positiveRealMoment σ 1 u + u * positiveRealMoment σ 2 u := by
    have heq : (fun w : ℝ => w * (u * w - 2) * exp (-w * u)) =
        fun w => u * (w ^ 2 * exp (-w * u)) - 2 * (w * exp (-w * u)) := by
      funext w
      ring
    rw [heq, integral_sub (h2.const_mul u) (h1.const_mul 2), integral_const_mul, integral_const_mul]
    simp only [positiveRealMoment, pow_one]
    ring
  rw [← he, pow_two, ← integral_prod_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  unfold widthLaguerrePair
  rw [show -(p.1 + p.2) * u = -p.1 * u + -p.2 * u by ring, exp_add]
  ring

theorem positive_laplace_laguerre_square_integrable {σ : Measure ℝ} [IsFiniteMeasure σ]
    (hp : ∀ᵐ w ∂σ, 0 < w) (hi : Integrable (scalarWidthPairMoment 2) (σ.prod σ))
    (hm : ∀ u : ℝ, 0 < u → ∀ n : ℕ, Integrable (fun w => w ^ n * exp (-w * u)) σ) :
    IntegrableOn (fun u => u * (-2 * positiveRealMoment σ 1 u + u * positiveRealMoment σ 2 u) ^ 2)
      (Ioi 0) := by
  apply (widthLaguerrePair_joint_integrable hp hi).integral_prod_right.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact (positive_laplace_laguerre_square_density u (by simpa only [pow_one] using hm u hu 1)
    (hm u hu 2)).symm

theorem positive_laplace_laguerre_square_integral {σ : Measure ℝ} [IsFiniteMeasure σ]
    (hp : ∀ᵐ w ∂σ, 0 < w) (hi : Integrable (scalarWidthPairMoment 2) (σ.prod σ))
    (hm : ∀ u : ℝ, 0 < u → ∀ n : ℕ, Integrable (fun w => w ^ n * exp (-w * u)) σ) :
    (∫ u in Ioi 0, u * (-2 * positiveRealMoment σ 1 u + u * positiveRealMoment σ 2 u) ^ 2) =
      6 * ∫ p, scalarWidthPairMoment 2 p ∂σ.prod σ := by
  calc
    _ = ∫ u in Ioi 0, ∫ p, widthLaguerrePair p u ∂σ.prod σ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      exact positive_laplace_laguerre_square_density u (by simpa only [pow_one] using hm u hu 1)
        (hm u hu 2)
    _ = ∫ p, (∫ u in Ioi 0, widthLaguerrePair p u) ∂σ.prod σ :=
      (integral_integral_swap (widthLaguerrePair_joint_integrable hp hi)).symm
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [positive_width_pair_ae hp] with p hp'
      exact widthLaguerrePair_fiber_integral (add_pos hp'.1 hp'.2)

end UV
