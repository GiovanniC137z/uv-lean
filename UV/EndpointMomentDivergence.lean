import UV.KernelMeasure

/-! The positive stable-half moment threshold and the divergent first
differentiated exponential moment at the finite tempering endpoint. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Topology

namespace UV

theorem oqed_zero_weighted_density (r : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    τ ^ (-r) * oqedDensity 0 τ =
      (2 * Real.sqrt Real.pi)⁻¹ *
        (τ ^ (-r - 3 / 2) * Real.exp (-(1 / (4 * τ)))) := by
  unfold oqedDensity oqedDensityCore
  simp only [Real.exp_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul,
    neg_zero, zero_sub, one_div]
  rw [show -r - 3 / 2 = -r + (-(3 : ℝ) / 2) by ring, Real.rpow_add hτ]
  ring

theorem oqed_zero_weighted_density_tail_lower (r : ℝ) {τ : ℝ} (hτ : 1 ≤ τ) :
    τ ^ (-r - 3 / 2) ≤ (2 * Real.sqrt Real.pi * Real.exp 1) *
      (τ ^ (-r) * oqedDensity 0 τ) := by
  have hτ0 : 0 < τ := zero_lt_one.trans_le hτ
  have hc : 2 * Real.sqrt Real.pi ≠ 0 := by positivity
  have he : 1 ≤ Real.exp (1 - 1 / (4 * τ)) := by
    apply Real.one_le_exp_iff.mpr
    have hq : 1 / (4 * τ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  rw [oqed_zero_weighted_density r hτ0]
  calc
    _ ≤ τ ^ (-r - 3 / 2) * Real.exp (1 - 1 / (4 * τ)) :=
      le_mul_of_one_le_right (Real.rpow_nonneg hτ0.le _) he
    _ = _ := by
      rw [Real.exp_sub]
      simp only [Real.exp_neg, div_eq_mul_inv]
      field_simp

theorem oqed_zero_weighted_density_not_integrable {r : ℝ} (hr : r ≤ -(1 / 2 : ℝ)) :
    ¬ IntegrableOn (fun τ : ℝ => τ ^ (-r) * oqedDensity 0 τ) (Ioi 0) := by
  intro hi
  have hp : IntegrableOn (fun τ : ℝ => τ ^ (-r - 3 / 2)) (Ioi 1) := by
    apply ((hi.mono_set (Ioi_subset_Ioi (show (0 : ℝ) ≤ 1 by norm_num))).const_mul
      (2 * Real.sqrt Real.pi * Real.exp 1)).mono'
    · exact (measurable_id.pow_const _).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [show (1 : ℝ) < τ from hτ]) _)]
      exact oqed_zero_weighted_density_tail_lower r hτ.le
  have h := (integrableOn_Ioi_rpow_iff (show (0 : ℝ) < 1 by norm_num)).mp hp
  linarith

theorem oqed_zero_inverseMoment_infinite {r : ℝ} (hr : r ≤ -(1 / 2 : ℝ)) :
    inverseMoment (oqedMeasure 0) r = ∞ := by
  rw [oqedInverseMoment_eq]
  by_contra h
  have hn : ∀ᵐ τ : ℝ ∂volume.restrict (Ioi 0),
      0 ≤ τ ^ (-r) * oqedDensity 0 τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    exact mul_nonneg (Real.rpow_nonneg hτ.le _) (oqedDensity_nonneg _ _ hτ.le)
  have hi : IntegrableOn (fun τ : ℝ => τ ^ (-r) * oqedDensity 0 τ) (Ioi 0) := by
    refine ⟨?_, (hasFiniteIntegral_iff_ofReal hn).mpr (lt_top_iff_ne_top.mpr h)⟩
    exact ((measurable_id.pow_const _).mul (oqedDensity_measurable 0)).aestronglyMeasurable
  exact oqed_zero_weighted_density_not_integrable hr hi

theorem oqed_zero_inverseMoment_finite_iff (r : ℝ) :
    inverseMoment (oqedMeasure 0) r < ∞ ↔ -(1 / 2 : ℝ) < r := by
  constructor
  · intro h
    by_contra hr
    rw [oqed_zero_inverseMoment_infinite (le_of_not_gt hr)] at h
    exact lt_irrefl _ h
  · exact oqedInverseMoment_finite 0

theorem oqed_zero_firstMoment_infinite :
    (∫⁻ τ : ℝ, ENNReal.ofReal τ ∂oqedMeasure 0) = ∞ := by
  have hp : ∀ᵐ τ ∂oqedMeasure 0, 0 < τ := by
    unfold oqedMeasure
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  have hrestrict : (oqedMeasure 0).restrict (Ioi 0) = oqedMeasure 0 :=
    Measure.restrict_eq_self_of_ae_mem hp
  have h := oqed_zero_inverseMoment_infinite (r := -1) (by norm_num)
  simpa only [inverseMoment, neg_neg, Real.rpow_one, hrestrict] using h

/-- Although the zeroth endpoint exponential moment is finite, its first
derivative integral is genuinely infinite; no Bochner default value is used. -/
theorem oqed_exponential_endpoint_firstMoment_infinite (μ : ℝ) :
    (∫⁻ τ : ℝ, ENNReal.ofReal τ * ENNReal.ofReal (Real.exp (μ ^ 2 * τ))
      ∂oqedMeasure μ) = ∞ := by
  have ht := oqedMeasure_exponential_endpoint μ
  have he : (∫⁻ τ : ℝ, ENNReal.ofReal τ * ENNReal.ofReal (Real.exp (μ ^ 2 * τ))
      ∂oqedMeasure μ) =
      ∫⁻ τ : ℝ, ENNReal.ofReal τ ∂(oqedMeasure μ).withDensity
        (fun τ => ENNReal.ofReal (Real.exp (μ ^ 2 * τ))) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    apply lintegral_congr
    intro τ
    exact mul_comm _ _
  rw [he, ht, lintegral_smul_measure, oqed_zero_firstMoment_infinite, smul_eq_mul,
    ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos μ)))]

end UV
