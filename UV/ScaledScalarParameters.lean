import UV.ScalarParameterTonelli

/-! The explicit source scale a² and original independent line times in
the general Tonelli parameter formula. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace UV

def scaledPositiveHeatLaw (a : ℝ) (ρ : Measure ℝ) : Measure ℝ :=
  Measure.map (fun τ : ℝ => a ^ 2 * τ) ρ

instance scaledPositiveHeatLaw_finite (a : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    IsFiniteMeasure (scaledPositiveHeatLaw a ρ) := by
  unfold scaledPositiveHeatLaw
  infer_instance

theorem scaledPositiveHeatLaw_laplace (a : ℝ) (ρ : Measure ℝ) (u : ℝ) :
    laplace (scaledPositiveHeatLaw a ρ) u = laplace ρ (a ^ 2 * u) := by
  unfold laplace scaledPositiveHeatLaw
  rw [integral_map (by fun_prop) (by fun_prop)]
  congr 1
  funext τ
  congr 1
  ring

theorem scaledPositiveHeatLaw_positive {a : ℝ} (ha : 0 < a) (ρ : Measure ℝ)
    (hp : ∀ᵐ τ ∂ρ, 0 < τ) :
    ∀ᵐ τ ∂scaledPositiveHeatLaw a ρ, 0 < τ := by
  rw [scaledPositiveHeatLaw, ae_map_iff (by fun_prop) measurableSet_Ioi]
  filter_upwards [hp] with τ hτ
  exact mul_pos (sq_pos_of_pos ha) hτ

theorem scaledPositiveHeatLaw_no_negative {a : ℝ} (ha : 0 < a) (ρ : Measure ℝ)
    (hp : ∀ᵐ τ ∂ρ, 0 < τ) : scaledPositiveHeatLaw a ρ (Iio 0) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [scaledPositiveHeatLaw_positive ha ρ hp] with τ hτ
  exact not_lt_of_ge hτ.le

theorem scaledPositiveHeatLaw_no_zero {a : ℝ} (ha : 0 < a) (ρ : Measure ℝ)
    (hp : ∀ᵐ τ ∂ρ, 0 < τ) : scaledPositiveHeatLaw a ρ {0} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [scaledPositiveHeatLaw_positive ha ρ hp] with τ hτ
  exact hτ.ne'

def scaleScalarLineTime (a : ℝ) (t : ScalarLineTime) : ScalarLineTime :=
  (a ^ 2 * t.1, t.2)

def scaleScalarTwoTime (a : ℝ) (p : ScalarTwoTime) : ScalarTwoTime :=
  (scaleScalarLineTime a p.1, scaleScalarLineTime a p.2)

theorem scalarProperLineBase_scaled (a : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    scalarProperLineBase (scaledPositiveHeatLaw a ρ) =
      Measure.map (scaleScalarLineTime a) (scalarProperLineBase ρ) := by
  unfold scalarProperLineBase scaledPositiveHeatLaw
  have h := Measure.map_prod_map ρ (volume.restrict (Ioi (0 : ℝ)))
    (by fun_prop : Measurable (fun τ : ℝ => a ^ 2 * τ)) measurable_id
  simpa only [Measure.map_id, Prod.map, id_eq, scaleScalarLineTime] using h

theorem scalarProperBase_scaled (a : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    scalarProperBase (scaledPositiveHeatLaw a ρ) =
      Measure.map (scaleScalarTwoTime a) (scalarProperBase ρ) := by
  unfold scalarProperBase
  rw [scalarProperLineBase_scaled]
  exact Measure.map_prod_map _ _
    (by unfold scaleScalarLineTime; fun_prop)
    (by unfold scaleScalarLineTime; fun_prop)

def sourceScalarWidth (a : ℝ) (t : ScalarLineTime) : ℝ := a ^ 2 * t.1 + t.2

/-- Exact eq:two-line-parameters, including the source's original four
independent time variables and its explicit scale a². Both sides are
extended nonnegative integrals, so the statement also detects divergence. -/
theorem two_line_source_parameters_tonelli {a m : ℝ} (ha : 0 < a) (hm : 0 < m)
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ τ ∂ρ, 0 < τ) (P : ScalarMomentum) :
    (∫⁻ q : ScalarMomentum, ENNReal.ofReal ((2 * Real.pi) ^ (-4 : ℤ) *
      (laplace ρ (a ^ 2 * ‖q‖ ^ 2) / (‖q‖ ^ 2 + m ^ 2) *
        (laplace ρ (a ^ 2 * ‖q + P‖ ^ 2) / (‖q + P‖ ^ 2 + m ^ 2))))) =
      ∫⁻ p, ENNReal.ofReal
        (Real.exp (-(m ^ 2) * (p.1.2 + p.2.2)) *
          Real.exp (-(sourceScalarWidth a p.1 * sourceScalarWidth a p.2 /
            (sourceScalarWidth a p.1 + sourceScalarWidth a p.2)) * ‖P‖ ^ 2) /
          (16 * Real.pi ^ 2 * (sourceScalarWidth a p.1 + sourceScalarWidth a p.2) ^ 2))
        ∂scalarProperBase ρ := by
  have h := scalarMeasureBubbleExtended_parameters (scaledPositiveHeatLaw a ρ)
    (scaledPositiveHeatLaw_no_negative ha ρ hp) (scaledPositiveHeatLaw_no_zero ha ρ hp) hm P
  unfold scalarMeasureBubbleExtended at h
  simp only [scaledPositiveHeatLaw_laplace] at h
  rw [scalarProperBase_scaled, lintegral_map (by
    exact ((scalarProperDensity_measurable m).mul
      ((scalarProperLambda_measurable.neg.mul_const (‖P‖ ^ 2)).exp)).ennreal_ofReal)
    (by unfold scaleScalarTwoTime scaleScalarLineTime; fun_prop)] at h
  convert h using 1
  apply lintegral_congr
  intro p
  congr 1
  dsimp [scalarProperDensity, scalarProperLambda, scalarProperWidth,
    scaleScalarTwoTime, scaleScalarLineTime, sourceScalarWidth]
  ring

end UV
