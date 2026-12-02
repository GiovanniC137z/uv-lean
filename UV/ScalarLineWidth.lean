import UV.ScalarLaplace

/-! A finite positive measure on the total line width τ+α.  Its Laplace
transform is the literal dressed massive scalar propagator. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ENNReal

namespace UV

def scalarLineWeight (m : ℝ) (t : ScalarLineTime) : ℝ := exp (-(m ^ 2) * t.2)

def scalarLineWidthBase (ρ : Measure ℝ) (m : ℝ) : Measure ScalarLineTime :=
  (scalarProperLineBase ρ).withDensity (fun t => ENNReal.ofReal (scalarLineWeight m t))

def scalarLineWidthMeasure (ρ : Measure ℝ) (m : ℝ) : Measure ℝ :=
  Measure.map scalarProperWidth (scalarLineWidthBase ρ m)

@[measurability, fun_prop] theorem scalarProperWidth_measurable : Measurable scalarProperWidth := by
  unfold scalarProperWidth
  fun_prop

@[measurability, fun_prop] theorem scalarLineWeight_measurable (m : ℝ) :
    Measurable (scalarLineWeight m) := by
  unfold scalarLineWeight
  fun_prop

theorem scalarLineWeight_nonneg (m : ℝ) (t : ScalarLineTime) :
    0 ≤ scalarLineWeight m t := (exp_pos _).le

theorem scalarLineWeight_integrable (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {m : ℝ} (hm : 0 < m) : Integrable (scalarLineWeight m) (scalarProperLineBase ρ) := by
  have hα := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hm)) 0
  simpa only [scalarLineWeight, one_mul] using (integrable_const (μ := ρ) (1 : ℝ)).mul_prod hα

theorem scalarLineWidthBase_finite (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {m : ℝ} (hm : 0 < m) : IsFiniteMeasure (scalarLineWidthBase ρ m) := by
  unfold scalarLineWidthBase
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal (scalarLineWeight_integrable ρ hm)
    (Eventually.of_forall (scalarLineWeight_nonneg m))]
  exact ENNReal.ofReal_ne_top

theorem scalarLineWidthMeasure_finite (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {m : ℝ} (hm : 0 < m) : IsFiniteMeasure (scalarLineWidthMeasure ρ m) := by
  letI := scalarLineWidthBase_finite ρ hm
  unfold scalarLineWidthMeasure
  infer_instance

theorem scalarLineWidthMeasure_positive (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0) (m : ℝ) :
    ∀ᵐ w ∂scalarLineWidthMeasure ρ m, 0 < w := by
  rw [ae_iff]
  unfold scalarLineWidthMeasure
  have hs : MeasurableSet {w : ℝ | ¬0 < w} := by
    simpa only [not_lt] using (measurableSet_Iic : MeasurableSet (Iic (0 : ℝ)))
  rw [Measure.map_apply scalarProperWidth_measurable hs]
  apply withDensity_absolutelyContinuous
  change (scalarProperLineBase ρ) {t | ¬0 < scalarProperWidth t} = 0
  rw [← ae_iff]
  filter_upwards [scalarProperLineBase_positive ρ hneg hzero] with t ht
  exact add_pos ht.1 ht.2

theorem scalarLineWidthMeasure_integral (ρ : Measure ℝ) (m : ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ w, f w ∂scalarLineWidthMeasure ρ m) =
      ∫ t, scalarLineWeight m t * f (scalarProperWidth t) ∂scalarProperLineBase ρ := by
  unfold scalarLineWidthMeasure scalarLineWidthBase
  rw [integral_map scalarProperWidth_measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (scalarLineWeight_measurable m).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (scalarLineWeight_nonneg _ _), smul_eq_mul]

theorem scalarLineWidthMeasure_integrable_iff (ρ : Measure ℝ) (m : ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable f (scalarLineWidthMeasure ρ m) ↔
      Integrable (fun t => scalarLineWeight m t * f (scalarProperWidth t)) (scalarProperLineBase ρ) := by
  unfold scalarLineWidthMeasure scalarLineWidthBase
  rw [integrable_map_measure hf.aestronglyMeasurable scalarProperWidth_measurable.aemeasurable,
    integrable_withDensity_iff_integrable_smul' (scalarLineWeight_measurable m).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (scalarLineWeight_nonneg _ _), smul_eq_mul, Function.comp_def]

theorem scalarLineWidthMeasure_laplace (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {u m : ℝ} (hu : 0 ≤ u) (hm : 0 < m) :
    positiveRealLaplace (scalarLineWidthMeasure ρ m) u = laplace ρ u / (u + m ^ 2) := by
  unfold positiveRealLaplace
  rw [scalarLineWidthMeasure_integral ρ m (by fun_prop)]
  convert scalarProperLineFactor_integral ρ hu hm using 1
  congr 1
  funext t
  unfold scalarLineWeight scalarProperWidth scalarProperLineFactor
  simp only [← exp_add]
  congr 1
  ring

theorem oqedLineWidthMeasure_exponential_integrable {a M m s : ℝ}
    (hsM : s ≤ M ^ 2) (hsm : s < m ^ 2) :
    Integrable (fun w => exp (s * w)) (scalarLineWidthMeasure (oqedHeatMeasure a M) m) := by
  rw [scalarLineWidthMeasure_integrable_iff _ _ (by fun_prop)]
  have hτ : Integrable (fun τ : ℝ => exp (s * τ)) (oqedHeatMeasure a M) := by
    refine ⟨by fun_prop, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (exp_pos _).le)).mpr
      (oqedHeatMeasure_exponentialMoment_finite a M hsM)
  have hα := integrableOn_exp_mul_Ioi (show -(m ^ 2 - s) < 0 by linarith) 0
  apply (hτ.mul_prod hα).congr
  filter_upwards with t
  dsimp only [scalarLineWeight, scalarProperWidth]
  simp only [← exp_add]
  congr 1
  ring

def scalarRadialLine (a M m u : ℝ) : ℝ := kernel a M u / (u + m ^ 2)

theorem scalarRadialLine_eq_laplace {a m u : ℝ} (ha : 0 ≤ a) (hm : 0 < m)
    (hu : 0 ≤ u) (M : ℝ) :
    scalarRadialLine a M m u = positiveRealLaplace
      (scalarLineWidthMeasure (oqedHeatMeasure a M) m) u := by
  rw [scalarLineWidthMeasure_laplace _ hu hm, oqedHeatMeasure_laplace ha hu]
  rfl

end UV
