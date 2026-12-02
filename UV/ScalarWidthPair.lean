import UV.ScalarLineWidth

/-! The exact pushforward bridge from the two line widths to the bubble
measure. No change of variables or exchange of an infinite series is assumed. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ENNReal

namespace UV

theorem scalarLineWidthBase_prod (ρ : Measure ℝ) [IsFiniteMeasure ρ] (m : ℝ) :
    (scalarLineWidthBase ρ m).prod (scalarLineWidthBase ρ m) =
      (scalarProperBase ρ).withDensity
        (fun p => ENNReal.ofReal (exp (-(m ^ 2) * (p.1.2 + p.2.2)))) := by
  unfold scalarLineWidthBase scalarProperBase
  rw [prod_withDensity₀ (scalarLineWeight_measurable m).ennreal_ofReal.aemeasurable
    (scalarLineWeight_measurable m).ennreal_ofReal.aemeasurable]
  apply withDensity_congr_ae
  filter_upwards with p
  rw [← ENNReal.ofReal_mul (scalarLineWeight_nonneg _ _)]
  congr 1
  unfold scalarLineWeight
  rw [← exp_add]
  congr 1
  ring

theorem scalarLineWidthMeasure_pair (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {m : ℝ} (hm : 0 < m) :
    (scalarLineWidthMeasure ρ m).prod (scalarLineWidthMeasure ρ m) =
      Measure.map (Prod.map scalarProperWidth scalarProperWidth)
        ((scalarProperBase ρ).withDensity
          (fun p => ENNReal.ofReal (exp (-(m ^ 2) * (p.1.2 + p.2.2))))) := by
  letI := scalarLineWidthBase_finite ρ hm
  unfold scalarLineWidthMeasure
  rw [Measure.map_prod_map _ _ scalarProperWidth_measurable scalarProperWidth_measurable,
    scalarLineWidthBase_prod]

theorem scalarLineWidthMeasure_pair_integral (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {m : ℝ} (hm : 0 < m) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    (∫ p, f p ∂(scalarLineWidthMeasure ρ m).prod (scalarLineWidthMeasure ρ m)) =
      ∫ p, exp (-(m ^ 2) * (p.1.2 + p.2.2)) *
        f (scalarProperWidth p.1, scalarProperWidth p.2) ∂scalarProperBase ρ := by
  rw [scalarLineWidthMeasure_pair ρ hm,
    integral_map (scalarProperWidth_measurable.prodMap scalarProperWidth_measurable).aemeasurable
      hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_nonneg _), smul_eq_mul ]
  rfl

theorem scalarLineWidthMeasure_pair_integrable_iff (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {m : ℝ} (hm : 0 < m) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    Integrable f ((scalarLineWidthMeasure ρ m).prod (scalarLineWidthMeasure ρ m)) ↔
      Integrable (fun p => exp (-(m ^ 2) * (p.1.2 + p.2.2)) *
        f (scalarProperWidth p.1, scalarProperWidth p.2)) (scalarProperBase ρ) := by
  rw [scalarLineWidthMeasure_pair ρ hm,
    integrable_map_measure hf.aestronglyMeasurable
      (scalarProperWidth_measurable.prodMap scalarProperWidth_measurable).aemeasurable,
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_nonneg _), smul_eq_mul, Function.comp_def ]
  rfl

def scalarWidthPairMoment (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  (p.1 * p.2) ^ n / (p.1 + p.2) ^ (n + 2)

@[measurability, fun_prop] theorem scalarWidthPairMoment_measurable (n : ℕ) :
    Measurable (scalarWidthPairMoment n) := by
  unfold scalarWidthPairMoment
  fun_prop

theorem scalarWidthPairMoment_density (m : ℝ) (n : ℕ) (p : ScalarTwoTime) :
    scalarProperDensity m p * scalarProperLambda p ^ n =
      (16 * Real.pi ^ 2)⁻¹ * (exp (-(m ^ 2) * (p.1.2 + p.2.2)) *
        scalarWidthPairMoment n (scalarProperWidth p.1, scalarProperWidth p.2)) := by
  unfold scalarProperDensity scalarProperLambda scalarWidthPairMoment
  simp only [div_eq_mul_inv, mul_inv_rev, pow_add, mul_pow, inv_pow]
  ring

theorem scalarLaplace_moment_as_width_pair (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {m : ℝ} (hm : 0 < m) (n : ℕ) :
    positiveRealMoment (scalarLaplaceMeasure ρ m) n 0 =
      (16 * Real.pi ^ 2)⁻¹ * ∫ p, scalarWidthPairMoment n p
        ∂(scalarLineWidthMeasure ρ m).prod (scalarLineWidthMeasure ρ m) := by
  simp only [positiveRealMoment, mul_zero, exp_zero, mul_one]
  rw [scalarLaplaceMeasure_integral _ _ (by fun_prop),
    scalarLineWidthMeasure_pair_integral ρ hm (scalarWidthPairMoment_measurable n),
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (scalarWidthPairMoment_density m n))

theorem scalarWidthPairMoment_integrable (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {m : ℝ} (hm : 0 < m) (n : ℕ)
    (hn : Integrable (fun w : ℝ => w ^ n) (scalarLaplaceMeasure ρ m)) :
    Integrable (scalarWidthPairMoment n)
      ((scalarLineWidthMeasure ρ m).prod (scalarLineWidthMeasure ρ m)) := by
  rw [scalarLineWidthMeasure_pair_integrable_iff ρ hm (scalarWidthPairMoment_measurable n)]
  have hi := (scalarLaplaceMeasure_integrable_iff ρ m (by fun_prop : Measurable (fun w : ℝ => w ^ n))).mp hn
  have he : (fun p => scalarProperDensity m p * scalarProperLambda p ^ n) =
      fun p => (16 * Real.pi ^ 2)⁻¹ * (exp (-(m ^ 2) * (p.1.2 + p.2.2)) *
        scalarWidthPairMoment n (scalarProperWidth p.1, scalarProperWidth p.2)) :=
    funext (scalarWidthPairMoment_density m n)
  rw [he] at hi
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity : (16 * Real.pi ^ 2)⁻¹ ≠ 0)) _).mp hi

end UV
