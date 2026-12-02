import UV.JointMajorant

/-! The actual four-dimensional one-line moment equals its Schwinger--Laplace
parameter integral. Absolute integrability and Fubini are derived from the
source's highest inverse moment, not assumed. -/
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal BigOperators

namespace UV

/-- The exact positive covariance moment Q_d, retaining its general infrared
prescription rather than replacing it by a massive model. -/
def actualSchwingerLineMoment (ρ : Measure ℝ) (E : ℝ → ℝ) (a d : ℝ) : ℝ :=
  ∫ q : LoopMomentum, ‖q‖ ^ d * laplace ρ (a ^ 2 * ‖q‖ ^ 2) *
    schwingerCovariance E (‖q‖ ^ 2)

/-- Literal equality `eq:one-line-moment`, including its pi and Gamma
normalization. The source positivity, no-atom and integrable infrared envelope
are retained; the inverse moment supplies absolute Fubini integrability. -/
theorem actualSchwingerLineMoment_parameter_identity
    (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0)
    {E : ℝ → ℝ} {α0 K a d : ℝ}
    (hmE : Measurable E) (hE : IntegrableOn E (Ioi 0))
    (hpos : ∀ α, 0 < α → 0 ≤ E α)
    (hα0 : 0 < α0) (hK : ∀ α ∈ Ioc 0 α0, E α ≤ K)
    (ha : 0 < a) (hd : 0 ≤ d) (hM : inverseMoment ρ (1 + d / 2) < ⊤) :
    actualSchwingerLineMoment ρ E a d = π ^ 2 * Gamma (2 + d / 2) *
      ∫ τ : ℝ, (∫ α : ℝ in Ioi 0,
        E α / (α + a ^ 2 * τ) ^ (2 + d / 2)) ∂ρ := by
  let F : LoopMomentum × (ℝ × ℝ) → ℝ := fun z =>
    ‖z.1‖ ^ d * (exp (-z.2.1 * (a ^ 2 * ‖z.1‖ ^ 2)) *
      (E z.2.2 * exp (-z.2.2 * ‖z.1‖ ^ 2)))
  have hmeas : AEStronglyMeasurable F
      (volume.prod (ρ.prod (volume.restrict (Ioi 0)))) := by
    dsimp only [F]
    fun_prop
  have hinner (q : LoopMomentum) :
      Integrable (fun t : ℝ × ℝ => F (q, t))
        (ρ.prod (volume.restrict (Ioi 0))) :=
    (schwinger_laplace_parameter_integrable ρ hneg hzero hE hpos
      (show 0 ≤ ‖q‖ ^ 2 by positivity)).const_mul (‖q‖ ^ d)
  have hnorm (q : LoopMomentum) :
      (∫ t : ℝ × ℝ, ‖F (q, t)‖ ∂(ρ.prod (volume.restrict (Ioi 0)))) =
      ‖q‖ ^ d * laplace ρ (a ^ 2 * ‖q‖ ^ 2) * schwingerCovariance E (‖q‖ ^ 2) := by
    simp only [F, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg q) d)]
    rw [integral_const_mul]
    have h := schwinger_laplace_parameter_norm_integral ρ hpos a (‖q‖ ^ 2)
    simp only [norm_mul] at h
    rw [h]
    ring
  have hjoint : Integrable F (volume.prod (ρ.prod (volume.restrict (Ioi 0)))) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨Filter.Eventually.of_forall hinner, ?_⟩
    simp_rw [hnorm]
    exact schwinger_damped_line_integrable ρ hneg hzero hmE hE hpos hα0 hK ha hd hM
  have hactual (q : LoopMomentum) :
      (∫ t : ℝ × ℝ, F (q, t) ∂(ρ.prod (volume.restrict (Ioi 0)))) =
      ‖q‖ ^ d * laplace ρ (a ^ 2 * ‖q‖ ^ 2) * schwingerCovariance E (‖q‖ ^ 2) := by
    dsimp only [F]
    rw [integral_const_mul, schwinger_laplace_parameter_integral]
    ring
  have hgaussian (τ α : ℝ) (hτ : 0 < τ) (hα : 0 < α) :
      (∫ q : LoopMomentum, F (q, (τ, α))) =
        (π ^ 2 * Gamma (2 + d / 2)) * (E α / (α + a ^ 2 * τ) ^ (2 + d / 2)) := by
    have hw : 0 < α + a ^ 2 * τ := by positivity
    have he : (fun q : LoopMomentum => F (q, (τ, α))) =
        fun q => E α * (‖q‖ ^ d * exp (-(α + a ^ 2 * τ) * ‖q‖ ^ 2)) := by
      ext q
      dsimp only [F]
      rw [show -(α + a ^ 2 * τ) * ‖q‖ ^ 2 =
        -τ * (a ^ 2 * ‖q‖ ^ 2) + -α * ‖q‖ ^ 2 by ring, exp_add]
      ring
    rw [he, integral_const_mul, schwinger_gaussian_weight_integral hd hw,
      Real.rpow_neg hw.le]
    ring
  unfold actualSchwingerLineMoment
  calc
    _ = ∫ q : LoopMomentum, ∫ t : ℝ × ℝ, F (q, t)
        ∂(ρ.prod (volume.restrict (Ioi 0))) := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun q => (hactual q).symm)
    _ = ∫ t : ℝ × ℝ, (∫ q : LoopMomentum, F (q, t))
        ∂(ρ.prod (volume.restrict (Ioi 0))) := integral_integral_swap hjoint
    _ = ∫ τ : ℝ, (∫ α : ℝ in Ioi 0, ∫ q : LoopMomentum, F (q, (τ, α))) ∂ρ := by
      exact integral_prod _ hjoint.integral_prod_right
    _ = ∫ τ : ℝ, (∫ α : ℝ in Ioi 0,
        (π ^ 2 * Gamma (2 + d / 2)) * (E α / (α + a ^ 2 * τ) ^ (2 + d / 2))) ∂ρ := by
      apply integral_congr_ae
      filter_upwards [ae_positive_of_support_no_atom ρ hneg hzero] with τ hτ
      apply setIntegral_congr_fun measurableSet_Ioi
      intro α hα
      exact hgaussian τ α hτ hα
    _ = _ := by simp_rw [integral_const_mul]

end UV
