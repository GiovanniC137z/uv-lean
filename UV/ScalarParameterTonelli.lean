import UV.ScalarLaplace

/-! The literal two-line parameter identity in extended nonnegative form.
Tonelli removes the old auxiliary M₂ hypothesis. Finite values recover the
ordinary Bochner identity from the same actual momentum integrand. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace UV

def scalarMeasureBubbleExtended (ρ : Measure ℝ) (m : ℝ) (P : ScalarMomentum) : ℝ≥0∞ :=
  ∫⁻ q : ScalarMomentum, ENNReal.ofReal ((2 * Real.pi) ^ (-4 : ℤ) *
    (laplace ρ (‖q‖ ^ 2) / (‖q‖ ^ 2 + m ^ 2) *
      (laplace ρ (‖q + P‖ ^ 2) / (‖q + P‖ ^ 2 + m ^ 2))))

theorem scalarProperJoint_integrable_parameters (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0)
    {m : ℝ} (hm : 0 < m) (P q : ScalarMomentum) :
    Integrable (fun p => scalarProperJoint m P p q) (scalarProperBase ρ) := by
  exact ((scalarProperLineFactor_integrable ρ hneg hzero (sq_nonneg _) hm).mul_prod
    (scalarProperLineFactor_integrable ρ hneg hzero (sq_nonneg _) hm)).const_mul _

theorem scalarProperJoint_parameter_lintegral (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0)
    {m : ℝ} (hm : 0 < m) (P q : ScalarMomentum) :
    (∫⁻ p, ENNReal.ofReal (scalarProperJoint m P p q) ∂scalarProperBase ρ) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-4 : ℤ) *
        (laplace ρ (‖q‖ ^ 2) / (‖q‖ ^ 2 + m ^ 2) *
          (laplace ρ (‖q + P‖ ^ 2) / (‖q + P‖ ^ 2 + m ^ 2)))) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (scalarProperJoint_integrable_parameters ρ hneg hzero hm P q)
    (Eventually.of_forall fun p => scalarProperJoint_nonneg m P p q),
    scalarProperJoint_parameter_integral ρ hm P q]

theorem scalarProperJoint_gaussian_lintegral (m : ℝ) (P : ScalarMomentum)
    {p : ScalarTwoTime} (hp : 0 < scalarProperWidth p.1 + scalarProperWidth p.2) :
    (∫⁻ q : ScalarMomentum, ENNReal.ofReal (scalarProperJoint m P p q)) =
      ENNReal.ofReal (scalarProperDensity m p * Real.exp (-scalarProperLambda p * ‖P‖ ^ 2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (scalarProperJoint_integrable_loop m P hp)
    (Eventually.of_forall fun q => scalarProperJoint_nonneg m P p q),
    scalarProperJoint_gaussian_integral m P hp]

/-- Every positive representing law satisfies the extended equality; no
inverse moment or loop-integrability premise is imposed. -/
theorem scalarMeasureBubbleExtended_parameters (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0)
    {m : ℝ} (hm : 0 < m) (P : ScalarMomentum) :
    scalarMeasureBubbleExtended ρ m P =
      ∫⁻ p, ENNReal.ofReal (scalarProperDensity m p *
        Real.exp (-scalarProperLambda p * ‖P‖ ^ 2)) ∂scalarProperBase ρ := by
  unfold scalarMeasureBubbleExtended
  simp_rw [← scalarProperJoint_parameter_lintegral ρ hneg hzero hm P]
  rw [lintegral_lintegral_swap (by
    unfold scalarProperJoint scalarProperLineFactor
    fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [scalarProperWidths_positive ρ hneg hzero] with p hp
  exact scalarProperJoint_gaussian_lintegral m P (add_pos hp.1 hp.2)

/-- If the original loop is integrable, its ordinary parameter formula
follows. Unlike the old M₂ sufficient condition, this imposes no particular
inverse-moment order on the representing law. -/
theorem scalarMeasureBubble_parameters_of_integrable (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0)
    {m : ℝ} (hm : 0 < m) (P : ScalarMomentum)
    (hi : Integrable (fun q : ScalarMomentum =>
      laplace ρ (‖q‖ ^ 2) / (‖q‖ ^ 2 + m ^ 2) *
        (laplace ρ (‖q + P‖ ^ 2) / (‖q + P‖ ^ 2 + m ^ 2)))) :
    scalarMeasureBubble ρ m P =
      ∫ p, scalarProperDensity m p * Real.exp (-scalarProperLambda p * ‖P‖ ^ 2)
        ∂scalarProperBase ρ := by
  have hpoint : ∀ q : ScalarMomentum, 0 ≤
      (2 * Real.pi) ^ (-4 : ℤ) *
        (laplace ρ (‖q‖ ^ 2) / (‖q‖ ^ 2 + m ^ 2) *
          (laplace ρ (‖q + P‖ ^ 2) / (‖q + P‖ ^ 2 + m ^ 2))) := by
    intro q
    have h1 : 0 ≤ laplace ρ (‖q‖ ^ 2) := integral_nonneg (fun _ => Real.exp_nonneg _)
    have h2 : 0 ≤ laplace ρ (‖q + P‖ ^ 2) := integral_nonneg (fun _ => Real.exp_nonneg _)
    positivity
  have he := scalarMeasureBubbleExtended_parameters ρ hneg hzero hm P
  unfold scalarMeasureBubbleExtended at he
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (Eventually.of_forall hpoint),
    integral_const_mul] at he
  have hR : Integrable (fun p => scalarProperDensity m p *
      Real.exp (-scalarProperLambda p * ‖P‖ ^ 2)) (scalarProperBase ρ) := by
    refine ⟨by
      apply Measurable.aestronglyMeasurable
      exact (scalarProperDensity_measurable m).mul
        ((scalarProperLambda_measurable.neg.mul_const (‖P‖ ^ 2)).exp), ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p =>
      mul_nonneg (scalarProperDensity_nonneg m p) (Real.exp_nonneg _))).mpr
    rw [← he]
    exact ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hR (Eventually.of_forall fun p =>
    mul_nonneg (scalarProperDensity_nonneg m p) (Real.exp_nonneg _))] at he
  apply (ENNReal.ofReal_eq_ofReal_iff _ _).mp he
  · exact integral_nonneg_of_ae (Eventually.of_forall hpoint) |>.trans_eq
      (integral_const_mul _ _)
  · exact integral_nonneg fun p =>
      mul_nonneg (scalarProperDensity_nonneg m p) (Real.exp_nonneg _)

end UV
