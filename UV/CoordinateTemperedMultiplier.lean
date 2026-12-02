import UV.CoordinateHeatCovariance
import Mathlib.Analysis.Distribution.FourierSchwartz

/-! Temperedness of the literal four-dimensional covariance multiplier for
every finite positive law supported on [0,∞). An atom at zero and divergent
inverse moments are allowed, and the mass may vanish. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped SchwartzMap ENNReal
namespace UV

theorem lineMeasure_ae_nonnegative (ρ : Measure ℝ) (hneg : ρ (Iio 0) = 0) :
    ∀ᵐ τ ∂ρ, 0 ≤ τ := by
  simpa only [ae_iff, not_le] using hneg

theorem finite_laplace_integrable_nonnegative (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun τ : ℝ => exp (-τ * u)) ρ := by
  apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
  filter_upwards [lineMeasure_ae_nonnegative ρ hneg] with τ hτ
  rw [Real.norm_of_nonneg (exp_nonneg _)]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ) hu)

theorem finite_laplace_le_total_mass (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) {u : ℝ} (hu : 0 ≤ u) :
    laplace ρ u ≤ ρ.real univ := by
  have h := integral_mono_ae (finite_laplace_integrable_nonnegative ρ hneg hu)
    (integrable_const (μ := ρ) (1 : ℝ))
    (show ∀ᵐ τ ∂ρ, exp (-τ * u) ≤ 1 from
      (lineMeasure_ae_nonnegative ρ hneg).mono (fun τ hτ =>
        exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ) hu)))
  simpa only [laplace, integral_const, smul_eq_mul, mul_one] using h

theorem finite_laplace_norm_measurable (ρ : Measure ℝ) [IsFiniteMeasure ρ] (a : ℝ) :
    Measurable (fun q : ScalarMomentum => laplace ρ (a ^ 2 * ‖q‖ ^ 2)) := by
  have h : StronglyMeasurable (fun p : ScalarMomentum × ℝ =>
      exp (-p.2 * (a ^ 2 * ‖p.1‖ ^ 2))) :=
    (show Continuous (fun p : ScalarMomentum × ℝ => exp (-p.2 * (a ^ 2 * ‖p.1‖ ^ 2)))
      by fun_prop).stronglyMeasurable
  exact h.integral_prod_right'.measurable

theorem measureCovarianceMultiplier_measurable (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (a m : ℝ) : Measurable (measureCovarianceMultiplier ρ a m) := by
  exact (finite_laplace_norm_measurable ρ a).div (by fun_prop)

theorem measureCovarianceMultiplier_coulomb_bound (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (a m : ℝ) {q : ScalarMomentum} (hq : q ≠ 0) :
    measureCovarianceMultiplier ρ a m q ≤ ρ.real univ * (‖q‖ ^ 2)⁻¹ := by
  have hq2 : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq)
  calc
    _ ≤ ρ.real univ / (‖q‖ ^ 2 + m ^ 2) :=
      div_le_div_of_nonneg_right (finite_laplace_le_total_mass ρ hneg (by positivity))
        (by positivity)
    _ ≤ ρ.real univ / ‖q‖ ^ 2 :=
      div_le_div_of_nonneg_left (measureReal_nonneg) hq2 (le_add_of_nonneg_right (sq_nonneg m))
    _ = _ := div_eq_mul_inv _ _

theorem coulomb_weighted_decay_integrable :
    Integrable (fun q : ScalarMomentum => (‖q‖ ^ 2)⁻¹ * (1 + ‖q‖) ^ (-6 : ℝ)) := by
  have hg : Integrable (fun q : ScalarMomentum => (‖q‖ ^ 2)⁻¹ * exp (-‖q‖ ^ 2)) := by
    have h := massless_gaussian_integrable (d := 0) (b := 1) (by norm_num) (by norm_num)
    simpa only [zero_sub, Real.rpow_neg (norm_nonneg _), Real.rpow_two, neg_one_mul] using h
  have hd : Integrable (fun q : ScalarMomentum => (1 + ‖q‖) ^ (-6 : ℝ)) := by
    apply integrable_one_add_norm
    norm_num [ScalarMomentum, finrank_euclideanSpace]
  apply ((hg.const_mul (exp 1)).add hd).mono' (by fun_prop)
  apply Eventually.of_forall
  intro q
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity)]
  have hd0 : 0 ≤ (1 + ‖q‖) ^ (-6 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hdi : (1 + ‖q‖) ^ (-6 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (norm_nonneg q)) (by norm_num)
  by_cases hq : ‖q‖ ≤ 1
  · have hsq : ‖q‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q]
    have he : 1 ≤ exp 1 * exp (-‖q‖ ^ 2) := by
      calc
        1 = exp 0 := exp_zero.symm
        _ ≤ exp (1 - ‖q‖ ^ 2) := exp_le_exp.mpr (by linarith)
        _ = _ := by simpa only [sub_eq_add_neg] using exp_add 1 (-‖q‖ ^ 2)
    have h := mul_le_mul_of_nonneg_left (hdi.trans he) (inv_nonneg.mpr (sq_nonneg ‖q‖))
    nlinarith
  · have hi : (‖q‖ ^ 2)⁻¹ ≤ 1 := by
      have hs : 1 ≤ ‖q‖ ^ 2 := by nlinarith [lt_of_not_ge hq, norm_nonneg q]
      simpa only [one_div, inv_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hs
    have h := mul_le_mul_of_nonneg_right hi hd0
    have hnonneg : 0 ≤ exp 1 * ((‖q‖ ^ 2)⁻¹ * exp (-‖q‖ ^ 2)) := by positivity
    linarith

theorem coulomb_dominated_measure_temperate {f : ScalarMomentum → ℝ}
    (hf : Measurable f) (hf0 : ∀ q, 0 ≤ f q) {C : ℝ}
    (hbound : ∀ q, q ≠ 0 → f q ≤ C * (‖q‖ ^ 2)⁻¹) :
    (volume.withDensity (fun q => ENNReal.ofReal (f q))).HasTemperateGrowth := by
  refine ⟨6, ?_⟩
  rw [integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (hf0 _), smul_eq_mul, Nat.cast_ofNat]
  apply (coulomb_weighted_decay_integrable.const_mul C).mono' (by fun_prop)
  have hq : ∀ᵐ q : ScalarMomentum, q ≠ 0 := by simp [ae_iff]
  filter_upwards [hq] with q hq
  rw [Real.norm_of_nonneg (mul_nonneg (hf0 q) (Real.rpow_nonneg (by positivity) _))]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hbound q hq)
    (Real.rpow_nonneg (show 0 ≤ 1 + ‖q‖ by positivity) (-6))

def coordinateMultiplierMeasure (ρ : Measure ℝ) (a m : ℝ) : Measure ScalarMomentum :=
  volume.withDensity (fun q => ENNReal.ofReal (measureCovarianceMultiplier ρ a m q))

theorem coordinateMultiplierMeasure_temperate (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (a m : ℝ) :
    (coordinateMultiplierMeasure ρ a m).HasTemperateGrowth :=
  coulomb_dominated_measure_temperate (measureCovarianceMultiplier_measurable ρ a m)
    (measureCovarianceMultiplier_nonneg ρ a m)
    (fun _ hq => measureCovarianceMultiplier_coulomb_bound ρ hneg a m hq)

theorem coordinateMultiplier_schwartz_integrable (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (a m : ℝ) (φ : 𝓢(ScalarMomentum, ℂ)) :
    Integrable (fun q => (measureCovarianceMultiplier ρ a m q : ℂ) * φ q) := by
  letI := coordinateMultiplierMeasure_temperate ρ hneg a m
  have h := (integrable_withDensity_iff_integrable_smul'
    (measureCovarianceMultiplier_measurable ρ a m).ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp
      (φ.integrable (μ := coordinateMultiplierMeasure ρ a m))
  simpa only [ENNReal.toReal_ofReal (measureCovarianceMultiplier_nonneg _ _ _ _),
    Complex.real_smul] using h

end UV
