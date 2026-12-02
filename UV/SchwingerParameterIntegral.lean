import UV.SchwingerEnvelope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The literal positive-parameter split estimate `eq:alpha-envelope-bound`,
including the proper-time tail. -/
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal BigOperators

namespace UV

theorem shifted_rpow_Ioi_integrable {γ κ : ℝ} (hγ : 1 < γ) (hκ : 0 < κ) :
    IntegrableOn (fun α : ℝ => (α + κ) ^ (-γ)) (Ioi 0) := by
  have hpre : (fun x : ℝ => x + κ) ⁻¹' Ioi κ = Ioi 0 := by
    ext x
    simp only [Set.mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith
  have h := (measurePreserving_add_right (volume : Measure ℝ) κ).integrableOn_comp_preimage
    (Homeomorph.addRight κ).measurableEmbedding
    (f := fun x : ℝ => x ^ (-γ)) (s := Ioi κ)
  rw [hpre] at h
  exact h.mpr (integrableOn_Ioi_rpow_of_lt (by linarith) hκ)

theorem shifted_rpow_Ioi_integral {γ κ : ℝ} (hγ : 1 < γ) (hκ : 0 < κ) :
    (∫ α : ℝ in Ioi 0, (α + κ) ^ (-γ)) = κ ^ (1 - γ) / (γ - 1) := by
  have hpre : (fun x : ℝ => x + κ) ⁻¹' Ioi κ = Ioi 0 := by
    ext x
    simp only [Set.mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith
  have h := (measurePreserving_add_right (volume : Measure ℝ) κ).setIntegral_preimage_emb
    (Homeomorph.addRight κ).measurableEmbedding (fun x : ℝ => x ^ (-γ)) (Ioi κ)
  rw [hpre, integral_Ioi_rpow_of_lt (by linarith) hκ] at h
  rw [h]
  have he : -γ + 1 = 1 - γ := by ring
  rw [he]
  rw [show 1 - γ = -(γ - 1) by ring]
  simp only [neg_div_neg_eq]

/-- The source numerator bound near zero and its finite full integral imply
the sharp shift power and the retained large-alpha term. -/
theorem schwinger_alpha_envelope_bound {E : ℝ → ℝ} {α0 K γ κ : ℝ}
    (hE : IntegrableOn E (Ioi 0)) (hpos : ∀ α, 0 < α → 0 ≤ E α)
    (hα0 : 0 < α0) (hK : ∀ α ∈ Ioc 0 α0, E α ≤ K)
    (hγ : 1 < γ) (hκ : 0 < κ) :
    IntegrableOn (fun α : ℝ => E α / (α + κ) ^ γ) (Ioi 0) ∧
    (∫ α : ℝ in Ioi 0, E α / (α + κ) ^ γ) ≤
      K / (γ - 1) * κ ^ (1 - γ) +
        α0 ^ (-γ) * (∫ α : ℝ in Ioi 0, E α) := by
  have hγ0 : 0 ≤ γ := le_trans zero_le_one hγ.le
  have hK0 : 0 ≤ K := (hpos α0 hα0).trans (hK α0 ⟨hα0, le_rfl⟩)
  have hi := ((shifted_rpow_Ioi_integrable hγ hκ).const_mul K).add
    (hE.const_mul (α0 ^ (-γ)))
  have hbound : ∀ α ∈ Ioi (0 : ℝ),
      ‖E α / (α + κ) ^ γ‖ ≤ K * (α + κ) ^ (-γ) + α0 ^ (-γ) * E α := by
    intro α hα
    have hακ : 0 < α + κ := add_pos hα hκ
    rw [Real.norm_of_nonneg (div_nonneg (hpos α hα) (Real.rpow_nonneg hακ.le _)),
      div_eq_mul_inv, ← Real.rpow_neg hακ.le]
    by_cases hle : α ≤ α0
    · have hfirst := mul_le_mul_of_nonneg_right (hK α ⟨hα, hle⟩)
        (Real.rpow_nonneg hακ.le (-γ))
      have htail := mul_nonneg (Real.rpow_nonneg hα0.le (-γ)) (hpos α hα)
      linarith
    · have hpow : (α + κ) ^ (-γ) ≤ α0 ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos hα0 (by linarith) (by linarith)
      have hfirst := mul_le_mul_of_nonneg_left hpow (hpos α hα)
      have hk := mul_nonneg hK0 (Real.rpow_nonneg hακ.le (-γ))
      nlinarith
  have hf : IntegrableOn (fun α : ℝ => E α / (α + κ) ^ γ) (Ioi 0) := by
    apply hi.mono' ?_ ?_
    · have hc : Continuous (fun α : ℝ => (α + κ) ^ γ) :=
        (continuous_id.add continuous_const).rpow_const (fun _ => Or.inr hγ0)
      exact (hE.aestronglyMeasurable.aemeasurable.div hc.measurable.aemeasurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
      exact hbound α hα
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∫ α : ℝ in Ioi 0, K * (α + κ) ^ (-γ) + α0 ^ (-γ) * E α := by
      apply integral_mono_ae hf hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hbound α hα)
    _ = _ := by
      rw [integral_add ((shifted_rpow_Ioi_integrable hγ hκ).const_mul K)
        (hE.const_mul (α0 ^ (-γ))), integral_const_mul, integral_const_mul,
        shifted_rpow_Ioi_integral hγ hκ]
      ring

end UV
