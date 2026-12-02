import UV.HeatMeasure
import UV.AnalyticScalar

/-! Public endpoints for the remaining elementary displayed estimates:
the uniform dimensionful inverse moment, uniform depth derivatives, and
the certified inverse-times-correction norm bound. -/

noncomputable section
open MeasureTheory Real
open scoped ENNReal

namespace UV

theorem oqed_dimensional_inverse_moment_uniform {a amin M μmax r : ℝ}
    (hmin : 0 < amin) (ha : amin ≤ a) (hμ : a * M ≤ μmax) (hr : 0 ≤ r) :
    inverseMoment (oqedHeatMeasure a M) r ≤
      ENNReal.ofReal (amin ^ (-2 * r) * Real.exp μmax *
        ((4 : ℝ) ^ r * Real.Gamma (r + 1 / 2) / Real.sqrt Real.pi)) := by
  have ha0 : 0 < a := hmin.trans_le ha
  have hr' : -(1 / 2 : ℝ) < r := by linarith
  have hΓ : 0 < r + 1 / 2 := by linarith
  have hc : 0 ≤ (4 : ℝ) ^ r * Real.Gamma (r + 1 / 2) / Real.sqrt Real.pi := by
    positivity
  have hscale : a ^ (-2 * r) ≤ amin ^ (-2 * r) :=
    Real.rpow_le_rpow_of_nonpos hmin ha (by nlinarith)
  have hm : inverseMoment (oqedMeasure (a * M)) r ≤
      ENNReal.ofReal (Real.exp μmax *
        ((4 : ℝ) ^ r * Real.Gamma (r + 1 / 2) / Real.sqrt Real.pi)) :=
    (oqedInverseMoment_bound (a * M) hr').trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hμ) hc))
  rw [oqedHeatMeasure_inverseMoment ha0]
  calc
    _ ≤ ENNReal.ofReal (amin ^ (-2 * r)) * ENNReal.ofReal (Real.exp μmax *
        ((4 : ℝ) ^ r * Real.Gamma (r + 1 / 2) / Real.sqrt Real.pi)) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hscale) hm
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hmin.le _)]
      congr 1
      ring

theorem oqed_dimensional_inverse_moment_uniform_real {a amin M μmax r : ℝ}
    (hmin : 0 < amin) (ha : amin ≤ a) (hμ : a * M ≤ μmax) (hr : 0 ≤ r) :
    a ^ (-2 * r) * (inverseMoment (oqedMeasure (a * M)) r).toReal ≤
      amin ^ (-2 * r) * Real.exp μmax *
        ((4 : ℝ) ^ r * Real.Gamma (r + 1 / 2) / Real.sqrt Real.pi) := by
  have ha0 : 0 < a := hmin.trans_le ha
  have hΓ : 0 < r + 1 / 2 := by linarith
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (oqed_dimensional_inverse_moment_uniform hmin ha hμ hr)
  rw [oqedHeatMeasure_inverseMoment ha0, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg ha0.le _),
    ENNReal.toReal_ofReal (by positivity)] at h
  exact h

theorem kernel_depth_derivative_abs {M u : ℝ} (hM : 0 ≤ M) (hu : 0 ≤ u)
    (n : ℕ) (a : ℝ) :
    |iteratedDeriv n (fun b => kernel b M u) a| =
      depthProfile M u ^ n * kernel a M u := by
  rw [kernel_iteratedDeriv_depth, abs_mul, abs_pow, abs_neg,
    abs_of_nonneg (depthProfile_nonneg hM hu), abs_of_pos (kernel_pos _ _ _)]

theorem kernel_depth_derivative_source_bound {a amin M u : ℝ}
    (ha : amin ≤ a) (hM : 0 ≤ M) (hu : 0 ≤ u) (n : ℕ) :
    |iteratedDeriv n (fun b => kernel b M u) a| ≤
      u ^ ((n : ℝ) / 2) * kernel amin M u := by
  rw [kernel_depth_derivative_abs hM hu]
  have hp : depthProfile M u ^ n ≤ (Real.sqrt u) ^ n :=
    pow_le_pow_left₀ (depthProfile_nonneg hM hu) (depthProfile_le_sqrt hM hu) n
  have he : (Real.sqrt u) ^ n = u ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu]
    congr 1
    ring
  rw [he] at hp
  exact mul_le_mul hp (kernel_antitone_depth ha hM hu)
    (kernel_pos _ _ _).le (Real.rpow_nonneg hu _)

theorem certified_left_product_norm_bound {A : Type*} [NormedRing A]
    (L X Y : A) {E : ℝ} (hE : ‖X - Y‖ ≤ E) :
    ‖L * X‖ ≤ ‖L‖ * (‖Y‖ + E) := by
  have hx : ‖X‖ ≤ ‖Y‖ + E := by
    calc
      _ = ‖Y + (X - Y)‖ := by congr 1; abel
      _ ≤ ‖Y‖ + ‖X - Y‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_left hE _
  exact (norm_mul_le L X).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg L))

theorem baseline_inverse_perturbation_norm_bound {A : Type*} [NormedRing A]
    (K₀ δKX δKY : A) {E : ℝ} (hE : ‖δKX - δKY‖ ≤ E) :
    ‖Ring.inverse K₀ * δKX‖ ≤ ‖Ring.inverse K₀‖ * (‖δKY‖ + E) :=
  certified_left_product_norm_bound (Ring.inverse K₀) δKX δKY hE

end UV
