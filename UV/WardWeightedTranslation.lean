import UV.WardCommonCutoff

/-! Common-cutoff translation for measurable functions with the actual
one-power weighted L1 control. Continuity at a massless pole is unnecessary. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped BigOperators Topology

namespace UV

theorem ward_tent_product_integrable_of_weighted
    {C : DiracMomentum → ℂ} (hC : Measurable C)
    (hW : Integrable (fun k => ‖C k‖ / (1 + ‖k‖)))
    {R : ℝ} (hR : 0 < R) (Q : DiracMomentum) :
    Integrable (fun k => (wardTentCutoff R (k - Q) : ℂ) * C k) := by
  have hm : Measurable (fun k => (wardTentCutoff R (k - Q) : ℂ) * C k) :=
    (Complex.continuous_ofReal.comp ((wardTentCutoff_continuous R).comp
      (continuous_id.sub continuous_const))).measurable.mul hC
  apply (hW.const_mul (1 + R + ‖Q‖)).mono' hm.aestronglyMeasurable
  filter_upwards with k
  by_cases hk : R ≤ ‖k - Q‖
  · rw [wardTentCutoff_zero hR hk, Complex.ofReal_zero, zero_mul, norm_zero]
    positivity
  · have hkR : ‖k - Q‖ < R := lt_of_not_ge hk
    have hn : ‖k‖ ≤ ‖k - Q‖ + ‖Q‖ := by
      simpa only [sub_add_cancel] using norm_add_le (k - Q) Q
    have hden : 0 < 1 + ‖k‖ := by positivity
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (wardTentCutoff_bounds hR (k - Q)).1]
    calc
      _ ≤ ‖C k‖ := mul_le_of_le_one_left (norm_nonneg _) (wardTentCutoff_bounds hR _).2
      _ = (1 + ‖k‖) * (‖C k‖ / (1 + ‖k‖)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- A genuinely integrable translation difference has zero integral
under the source weighted L1 bound, for merely measurable C. -/
theorem integral_translation_difference_eq_zero_of_measurable_weighted
    {C : DiracMomentum → ℂ} (hC : Measurable C) (Q : DiracMomentum)
    (hW : Integrable (fun k => ‖C k‖ / (1 + ‖k‖)))
    (hD : Integrable (fun k => C k - C (k + Q))) :
    (∫ k, C k - C (k + Q)) = 0 := by
  let D : ℕ → DiracMomentum → ℂ := fun n k =>
    (wardTentCutoff (n + 1) k : ℂ) * (C k - C (k + Q))
  let E : ℕ → DiracMomentum → ℂ := fun n k =>
    ((wardTentCutoff (n + 1) k - wardTentCutoff (n + 1) (k - Q) : ℝ) : ℂ) * C k
  have hDm (n : ℕ) : AEStronglyMeasurable (D n) volume := by
    exact ((Complex.continuous_ofReal.comp (wardTentCutoff_continuous (n + 1))).measurable.mul
      (hC.sub (hC.comp (continuous_id.add continuous_const).measurable))).aestronglyMeasurable
  have hEm (n : ℕ) : AEStronglyMeasurable (E n) volume := by
    exact ((Complex.continuous_ofReal.comp ((wardTentCutoff_continuous (n + 1)).sub
      ((wardTentCutoff_continuous (n + 1)).comp
        (continuous_id.sub continuous_const)))).measurable.mul hC).aestronglyMeasurable
  have hDb (n : ℕ) : ∀ᵐ k, ‖D n k‖ ≤ ‖C k - C (k + Q)‖ := by
    filter_upwards with k
    dsimp only [D]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (wardTentCutoff_bounds (by positivity : (0 : ℝ) < n + 1) k).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (wardTentCutoff_bounds (by positivity) k).2
  have hEb (n : ℕ) : ∀ᵐ k, ‖E n k‖ ≤
      (‖Q‖ * (2 + ‖Q‖)) * (‖C k‖ / (1 + ‖k‖)) := by
    filter_upwards with k
    dsimp only [E]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hh := wardTentCutoff_weighted_shift_difference
      (by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith : (1 : ℝ) ≤ n + 1) Q k
    have hden : 0 < 1 + ‖k‖ := by positivity
    have hcoef := (le_div_iff₀ hden).mpr hh
    have hb := mul_le_mul_of_nonneg_right hcoef (norm_nonneg (C k))
    convert hb using 1
    ring
  have hDl : ∀ᵐ k, Tendsto (fun n => D n k) atTop (𝓝 (C k - C (k + Q))) := by
    filter_upwards with k
    have hh := (Complex.continuous_ofReal.tendsto 1).comp (wardTentCutoff_tendsto k)
    simpa only [Complex.ofReal_one, one_mul] using hh.mul_const (C k - C (k + Q))
  have hEl : ∀ᵐ k, Tendsto (fun n => E n k) atTop (𝓝 (0 : ℂ)) := by
    filter_upwards with k
    have hh := (wardTentCutoff_tendsto k).sub (wardTentCutoff_tendsto (k - Q))
    have hh' := (Complex.continuous_ofReal.tendsto 0).comp (by simpa only [sub_self] using hh)
    simpa only [Complex.ofReal_zero, zero_mul] using hh'.mul_const (C k)
  have hDlim := tendsto_integral_of_dominated_convergence (fun k => ‖C k - C (k + Q)‖)
    hDm hD.norm hDb hDl
  have hElim := tendsto_integral_of_dominated_convergence
    (fun k => (‖Q‖ * (2 + ‖Q‖)) * (‖C k‖ / (1 + ‖k‖)))
    hEm (hW.const_mul _) hEb hEl
  have heq : ∀ n, (∫ k, D n k) = ∫ k, E n k := by
    intro n
    have hR : (0 : ℝ) < n + 1 := by positivity
    have h₀ := ward_tent_product_integrable_of_weighted hC hW hR (0 : DiracMomentum)
    simp only [sub_zero] at h₀
    have hMinus := ward_tent_product_integrable_of_weighted hC hW hR Q
    have hPlus : Integrable (fun k : DiracMomentum =>
        (wardTentCutoff (n + 1) k : ℂ) * C (k + Q)) := by
      have h := (measurePreserving_add_right (volume : Measure DiracMomentum) Q).integrable_comp_emb
        (Homeomorph.addRight Q).measurableEmbedding
        (g := fun k : DiracMomentum => (wardTentCutoff (n + 1) (k - Q) : ℂ) * C k)
      simpa only [Function.comp_def, add_sub_cancel_right] using h.mpr hMinus
    have hshift := integral_add_right_eq_self (μ := (volume : Measure DiracMomentum))
      (fun k : DiracMomentum => (wardTentCutoff (n + 1) (k - Q) : ℂ) * C k) Q
    simp only [add_sub_cancel_right] at hshift
    have hDeq : D n = (fun k => (wardTentCutoff (n + 1) k : ℂ) * C k -
        (wardTentCutoff (n + 1) k : ℂ) * C (k + Q)) := by funext k; dsimp [D]; ring
    have hEeq : E n = (fun k => (wardTentCutoff (n + 1) k : ℂ) * C k -
        (wardTentCutoff (n + 1) (k - Q) : ℂ) * C k) := by
      funext k
      dsimp only [E]
      push_cast
      ring
    rw [hDeq, hEeq, integral_sub h₀ hPlus, integral_sub h₀ hMinus, hshift]
  have hElim' : Tendsto (fun n => ∫ k, D n k) atTop (𝓝 (0 : ℂ)) := by
    simpa only [heq, integral_zero] using hElim
  exact tendsto_nhds_unique hDlim hElim'

end UV
