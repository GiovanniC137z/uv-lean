import UV.TwoBodyAxialPhaseSpace

/-! Global density bounds and integrability of actual energy-test pairings. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal
namespace UV

theorem twoBodyPhaseDensity_bounds (m p E : ℝ) :
    0 ≤ twoBodyPhaseDensity m p E ∧ twoBodyPhaseDensity m p E ≤ 1 / (8 * Real.pi) := by
  unfold twoBodyPhaseDensity
  split_ifs with h
  · have hs0 : 0 < E ^ 2 - p ^ 2 := lt_of_le_of_lt (by positivity) h.2
    have hb : twoBodyBeta m (E ^ 2 - p ^ 2) ≤ 1 := by
      unfold twoBodyBeta
      apply (sqrt_le_iff).mpr
      constructor
      · norm_num
      · have hh : 0 ≤ 4 * m ^ 2 / (E ^ 2 - p ^ 2) := by positivity
        linarith
    constructor
    · exact div_nonneg (sqrt_nonneg _) (by positivity)
    · exact div_le_div_of_nonneg_right hb (by positivity)
  · exact ⟨le_rfl, by positivity⟩

theorem twoBodyPhaseDensity_smul_integrable {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (m p : ℝ) {f : ℝ → V} (hf : Integrable f) :
    Integrable (fun E => twoBodyPhaseDensity m p E • f E) := by
  apply (hf.norm.const_mul (1 / (8 * Real.pi))).mono'
  · exact (twoBodyPhaseDensity_measurable m p).aestronglyMeasurable.smul hf.aestronglyMeasurable
  · exact Eventually.of_forall (fun E => by
      rw [norm_smul, Real.norm_of_nonneg (twoBodyPhaseDensity_bounds m p E).1]
      exact mul_le_mul_of_nonneg_right (twoBodyPhaseDensity_bounds m p E).2 (norm_nonneg _))

theorem twoBodyAxialEnergyMeasure_le_volume (m p : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    twoBodyAxialEnergyMeasure m p s ≤ ENNReal.ofReal (1 / (8 * Real.pi)) * volume s := by
  rw [twoBodyAxialEnergyMeasure_density, withDensity_apply _ hs]
  calc
    _ ≤ ∫⁻ _E : ℝ in s, ENNReal.ofReal (1 / (8 * Real.pi)) :=
      lintegral_mono (fun E => ENNReal.ofReal_le_ofReal (twoBodyPhaseDensity_bounds m p E).2)
    _ = _ := by simp

theorem twoBodyAxialEnergyMeasure_Icc_finite (m p a b : ℝ) :
    twoBodyAxialEnergyMeasure m p (Icc a b) < ∞ := by
  apply (twoBodyAxialEnergyMeasure_le_volume m p measurableSet_Icc).trans_lt
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)

end UV
