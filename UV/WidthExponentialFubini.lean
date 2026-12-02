import UV.ExponentialNaturalMoments
import UV.ScalarWidthPair

/-! Absolutely integrable proper-time monomials and their exact Fubini
integrals. Positivity of both widths supplies every exponential decay rate. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace UV

theorem positive_width_pair_ae {σ : Measure ℝ} [SFinite σ]
    (hp : ∀ᵐ w ∂σ, 0 < w) : ∀ᵐ p ∂σ.prod σ, 0 < p.1 ∧ 0 < p.2 := by
  have hs : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)).measurableSet
  rw [Measure.ae_prod_iff_ae_ae hs]
  filter_upwards [hp] with w hw
  filter_upwards [hp] with v hv
  exact ⟨hw, hv⟩

def widthExponentialMonomial (n : ℕ) (c : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (u : ℝ) : ℝ :=
  c p * u ^ n * exp (-(p.1 + p.2) * u)

theorem widthExponentialMonomial_fiber_integrable (n : ℕ) (c : ℝ × ℝ → ℝ)
    {p : ℝ × ℝ} (hp : 0 < p.1 + p.2) :
    IntegrableOn (widthExponentialMonomial n c p) (Ioi 0) := by
  unfold widthExponentialMonomial
  simpa only [mul_assoc] using
    (exponential_natural_moment_integrable n hp).const_mul (c p)

theorem widthExponentialMonomial_fiber_integral (n : ℕ) (c : ℝ × ℝ → ℝ)
    {p : ℝ × ℝ} (hp : 0 < p.1 + p.2) :
    (∫ u in Ioi 0, widthExponentialMonomial n c p u) =
      (n.factorial : ℝ) * (c p / (p.1 + p.2) ^ (n + 1)) := by
  unfold widthExponentialMonomial
  simp_rw [mul_assoc]
  rw [integral_const_mul, exponential_natural_moment_integral n hp]
  ring

theorem widthExponentialMonomial_joint_integrable {σ : Measure ℝ} [SFinite σ]
    (hp : ∀ᵐ w ∂σ, 0 < w) (n : ℕ) {c : ℝ × ℝ → ℝ} (hc : Measurable c)
    (hc0 : ∀ᵐ p ∂σ.prod σ, 0 ≤ c p)
    (hi : Integrable (fun p => c p / (p.1 + p.2) ^ (n + 1)) (σ.prod σ)) :
    Integrable (fun z : (ℝ × ℝ) × ℝ => widthExponentialMonomial n c z.1 z.2)
      ((σ.prod σ).prod (volume.restrict (Ioi 0))) := by
  have hm : StronglyMeasurable
      (fun z : (ℝ × ℝ) × ℝ => widthExponentialMonomial n c z.1 z.2) := by
    apply Measurable.stronglyMeasurable
    unfold widthExponentialMonomial
    fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [positive_width_pair_ae hp] with p hp'
    exact widthExponentialMonomial_fiber_integrable n c (add_pos hp'.1 hp'.2)
  · apply (hi.const_mul (n.factorial : ℝ)).congr
    filter_upwards [positive_width_pair_ae hp, hc0] with p hp' hc'
    have he : (∫ u in Ioi 0, ‖widthExponentialMonomial n c p u‖) =
        ∫ u in Ioi 0, widthExponentialMonomial n c p u := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      dsimp only [widthExponentialMonomial]
      exact Real.norm_of_nonneg (mul_nonneg (mul_nonneg hc' (pow_nonneg hu.le n)) (exp_nonneg _))
    rw [he, widthExponentialMonomial_fiber_integral n c (add_pos hp'.1 hp'.2)]

theorem widthExponentialMonomial_fubini {σ : Measure ℝ} [SFinite σ]
    (hp : ∀ᵐ w ∂σ, 0 < w) (n : ℕ) {c : ℝ × ℝ → ℝ} (hc : Measurable c)
    (hc0 : ∀ᵐ p ∂σ.prod σ, 0 ≤ c p)
    (hi : Integrable (fun p => c p / (p.1 + p.2) ^ (n + 1)) (σ.prod σ)) :
    (∫ u in Ioi 0, ∫ p, widthExponentialMonomial n c p u ∂σ.prod σ) =
      (n.factorial : ℝ) * ∫ p, c p / (p.1 + p.2) ^ (n + 1) ∂σ.prod σ := by
  have hj := widthExponentialMonomial_joint_integrable hp n hc hc0 hi
  rw [← integral_integral_swap hj, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [positive_width_pair_ae hp] with p hp'
  exact widthExponentialMonomial_fiber_integral n c (add_pos hp'.1 hp'.2)

theorem width_pair_ratio_integrable {σ : Measure ℝ} [IsFiniteMeasure σ]
    (hp : ∀ᵐ w ∂σ, 0 < w) :
    Integrable (fun p : ℝ × ℝ => p.1 * p.2 / (p.1 + p.2) ^ 2) (σ.prod σ) := by
  apply (integrable_const (μ := σ.prod σ) (1 / 4 : ℝ)).mono'
  · apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards [positive_width_pair_ae hp] with p hp'
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hp'.1.le hp'.2.le) (sq_nonneg _))]
    apply (div_le_iff₀ (sq_pos_of_pos (add_pos hp'.1 hp'.2))).mpr
    nlinarith [sq_nonneg (p.1 - p.2)]

theorem width_pair_summed_ratio_integrable {σ : Measure ℝ} [IsFiniteMeasure σ]
    (hp : ∀ᵐ w ∂σ, 0 < w) :
    Integrable (fun p : ℝ × ℝ => p.1 * p.2 * (p.1 + p.2) / (p.1 + p.2) ^ 3) (σ.prod σ) := by
  apply (width_pair_ratio_integrable hp).congr
  filter_upwards [positive_width_pair_ae hp] with p hp'
  field_simp [(add_pos hp'.1 hp'.2).ne']

end UV
