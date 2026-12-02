import UV.RemainingSpatialReflection
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Spatial L1 control of the actual heat covariance, including zero mass.
The only exceptional spatial momentum is the null singleton {0}; no altered
covariance or localized spectral cutoff is substituted. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace UV

theorem spatial_gaussian_inverse_square_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : SpatialReflectionMomentum => Real.exp (-t * ‖p‖ ^ 2) / ‖p‖ ^ 2) := by
  rw [integrable_fun_norm_addHaar (E := SpatialReflectionMomentum) volume
    (f := fun r : ℝ => Real.exp (-t * r ^ 2) / r ^ 2)]
  apply ((integrable_exp_neg_mul_sq ht).integrableOn).congr_fun _ measurableSet_Ioi
  intro r hr
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub, smul_eq_mul]
  field_simp [ne_of_gt (show 0 < r from hr)]

theorem spatialHeatCovariance_spatial_measurable (t m u : ℝ) :
    StronglyMeasurable (fun p : SpatialReflectionMomentum => spatialHeatCovariance t m p u) := by
  have hF : StronglyMeasurable (fun z : SpatialReflectionMomentum × ℝ =>
      Real.cos (z.2 * u) * heatTimeWeight t (spatialHeatFrequency m z.1) z.2) := by
    apply Measurable.stronglyMeasurable
    unfold heatTimeWeight spatialHeatFrequency
    fun_prop
  have hI := hF.integral_prod_right' (ν := volume)
  unfold spatialHeatCovariance heatTimeCovariance
  exact (by fun_prop : Measurable (fun p : SpatialReflectionMomentum =>
    Real.exp (-t * ‖p‖ ^ 2))).stronglyMeasurable.mul (stronglyMeasurable_const.mul hI)

theorem spatialHeatCovariance_inverse_square_bound {t : ℝ} (ht : 0 < t)
    (m u : ℝ) {p : SpatialReflectionMomentum} (hp : p ≠ 0) :
    ‖spatialHeatCovariance t m p u‖ ≤
      (((2 * Real.pi)⁻¹ * ∫ q : ℝ, Real.exp (-t * q ^ 2)) *
        (Real.exp (-t * ‖p‖ ^ 2) / ‖p‖ ^ 2)) := by
  have hr : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp)
  have hw : 0 < spatialHeatFrequency m p := by
    unfold spatialHeatFrequency
    apply Real.sqrt_pos.mpr
    linarith [sq_nonneg m]
  have hbound (q : ℝ) :
      ‖Real.cos (q * u) * heatTimeWeight t (spatialHeatFrequency m p) q‖ ≤
        Real.exp (-t * q ^ 2) / ‖p‖ ^ 2 := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (heatTimeWeight_pos hw).le]
    calc
      _ ≤ heatTimeWeight t (spatialHeatFrequency m p) q :=
        mul_le_of_le_one_left (heatTimeWeight_pos hw).le (Real.abs_cos_le_one _)
      _ ≤ _ := by
        unfold heatTimeWeight
        rw [spatialHeatFrequency_sq]
        apply div_le_div_of_nonneg_left (Real.exp_nonneg _) hr
        nlinarith [sq_nonneg q, sq_nonneg m]
  have hi := (integrable_exp_neg_mul_sq ht).div_const (‖p‖ ^ 2)
  have hb := norm_integral_le_of_norm_le hi (Eventually.of_forall hbound)
  have hc : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  unfold spatialHeatCovariance heatTimeCovariance
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), norm_mul,
    Real.norm_of_nonneg hc]
  calc
    _ ≤ Real.exp (-t * ‖p‖ ^ 2) * ((2 * Real.pi)⁻¹ *
        ∫ q : ℝ, Real.exp (-t * q ^ 2) / ‖p‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hc) (Real.exp_nonneg _)
    _ = _ := by rw [integral_div]; ring

/-- Actual spatial integrability for every real mass, including m=0. The
origin is discarded only as a Lebesgue-null singleton, not by changing W. -/
theorem spatialHeatCovariance_spatial_integrable_all_mass {t : ℝ} (ht : 0 < t)
    (m u : ℝ) : Integrable (fun p : SpatialReflectionMomentum => spatialHeatCovariance t m p u) := by
  have hne : ∀ᵐ p : SpatialReflectionMomentum, p ≠ 0 := by
    rw [ae_iff]
    simp
  apply ((spatial_gaussian_inverse_square_integrable ht).const_mul
    ((2 * Real.pi)⁻¹ * ∫ q : ℝ, Real.exp (-t * q ^ 2))).mono'
    (spatialHeatCovariance_spatial_measurable t m u).aestronglyMeasurable
  filter_upwards [hne] with p hp
  exact spatialHeatCovariance_inverse_square_bound ht m u hp

end UV
