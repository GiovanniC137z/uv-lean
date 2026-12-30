import UV.WeightedModeCost

/-! The lower bound is valid for extended Lᵠ norms, without a moment cutoff. -/
noncomputable section
namespace UV.WeightedMode
open Real MeasureTheory ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {W Y : Ω → ℝ} {η q : ℝ}

theorem full_cost (hY : MeasurePreserving Y μ (gaussianReal 0 1))
    (hq : 1<q) (hw : 0 ≤ᵐ[μ] W)
    (hp : 0<∫ ω,W ω ∂μ) (hη : 0<η)
    (hm : (∫ ω,W ω*Y ω^2 ∂μ) = η*(∫ ω,W ω ∂μ)) :
    0<coeff q ∧ ENNReal.ofReal (coeff q*η^(-(1-1/q)/2)*(∫ ω,W ω ∂μ)) ≤
      eLpNorm W (ENNReal.ofReal q) μ := by
  refine ⟨by unfold coeff; positivity, ?_⟩
  rcases eq_or_lt_of_le (le_top : eLpNorm W (ENNReal.ofReal q) μ ≤ ⊤) with he|he
  · rw [he];exact le_top
  have hi : Integrable W μ := by
    by_contra hn
    exact hp.ne' (integral_undef hn)
  have hq' : 0<q := by linarith
  have hW : MemLp W (ENNReal.ofReal q) μ := ⟨hi.aestronglyMeasurable,he⟩
  have hd : (∫ ω,‖W ω‖^q ∂μ) = ∫ ω,W ω^q ∂μ := by
    apply integral_congr_ae
    filter_upwards [hw] with ω hω
    rw [norm_of_nonneg hω]
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hq').ne'
    ENNReal.ofReal_ne_top hW,ENNReal.toReal_ofReal hq'.le,hd,← one_div]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hp).mp (cost hY hq hw hW hp hη hm).2)

end UV.WeightedMode
