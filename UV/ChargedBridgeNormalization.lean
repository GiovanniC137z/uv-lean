import UV.ChargedBridgeDuration
import UV.ExponentialIntegral

/-! The distinct logarithmic normalization test at zero inverse order,
and normalization of the shared duration for charged radial modes. -/

noncomputable section
open Set MeasureTheory Real
open scoped ENNReal
namespace UV.ChargedBridge

private theorem zero_clock {r : ℝ} (hr : 0 < r) :
    shortClockMass 0 r = ENNReal.ofReal (exponentialIntegral (r^2)) := by
  rw [short_clock_gamma 0 hr]
  simp only [mul_zero,rpow_zero,ENNReal.ofReal_one,one_mul,upperGammaMass,zero_sub,rpow_neg_one]
  rw [←ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    unfold exponentialIntegral
    apply integral_congr_ae
    filter_upwards with t
    ring
  · simpa only [div_eq_inv_mul] using exponentialIntegral_integrable (sq_pos_of_pos hr)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (inv_nonneg.mpr ((sq_nonneg r).trans (le_of_lt ht))) (exp_pos _).le

private theorem zero_clock_integrable_iff (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ r ∂μ, r ∈ Ioc (0:ℝ) 1) :
    (∫⁻ r, shortClockMass 0 r ∂μ) < ⊤ ↔
      (∫⁻ r, ENNReal.ofReal (-log r) ∂μ) < ⊤ := by
  let X := fun r : ℝ => ENNReal.ofReal (-log r)
  let C := ENNReal.ofReal (1+|eulerMascheroniConstant|)
  have cfin : C * μ univ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have localBounds {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) :
      shortClockMass 0 r ≤ C + 2*X r ∧ X r ≤ C + shortClockMass 0 r := by
    have hp := exponentialIntegral_error_bound (sq_pos_of_pos hr.1)
    rw [log_pow] at hp
    norm_num at hp
    have hlog := log_nonpos hr.1.le hr.2
    have hs : r^2 ≤ 1 := by nlinarith [mul_nonneg hr.1.le (sub_nonneg.mpr hr.2),hr.2]
    obtain ⟨hl,hh⟩ := abs_le.mp (hp.trans hs)
    rw [zero_clock hr.1]
    have he : (2:ℝ≥0∞)*X r = ENNReal.ofReal (2*(-log r)) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]; norm_num [X]
    rw [he]
    constructor
    · exact (ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le eulerMascheroniConstant] :
        exponentialIntegral (r^2) ≤ (1+|eulerMascheroniConstant|)+2*(-log r))).trans ENNReal.ofReal_add_le
    · exact (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self eulerMascheroniConstant] :
        -log r ≤ (1+|eulerMascheroniConstant|) + exponentialIntegral (r^2))).trans ENNReal.ofReal_add_le
  have low := lintegral_mono_ae (hμ.mono (fun _ hr => (localBounds hr).2))
  have high := lintegral_mono_ae (hμ.mono (fun _ hr => (localBounds hr).1))
  rw [lintegral_add_left measurable_const,lintegral_const] at low high
  rw [lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)] at high
  constructor
  · exact fun h => low.trans_lt (ENNReal.add_lt_top.mpr ⟨cfin,h⟩)
  · exact fun h => high.trans_lt (ENNReal.add_lt_top.mpr ⟨cfin,ENNReal.mul_lt_top (by norm_num) h⟩)

/-- The full free return has finite mass precisely under the logarithmic
midpoint condition, including midpoint laws with no positive inverse moment. -/
theorem duration_normalization_iff (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ r ∂μ, r ∈ Ioc (0:ℝ) 1) :
    durationMeasure μ univ < ⊤ ↔ (∫⁻ r, ENNReal.ofReal (-log r) ∂μ) < ⊤ := by
  rw [←zero_clock_integrable_iff μ hμ]
  let c := ENNReal.ofReal (exp (-1)/(2*π))
  let C := ENNReal.ofReal ((2*π)⁻¹)
  have hc : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have lo := lintegral_mono (μ := μ) (fun r => (short_clock_return_bounds 0 r).1)
  have hi := lintegral_mono (μ := μ) (fun r => (short_clock_return_bounds 0 r).2)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at lo hi
  constructor
  · intro h
    have hshort := duration_short_moment μ 0
    simp only [neg_zero,rpow_zero,ENNReal.ofReal_one,setLIntegral_one] at hshort
    have hfin := (measure_mono (subset_univ (Ioc (0:ℝ) 1)) : durationMeasure μ (Ioc 0 1) ≤ _).trans_lt h
    by_contra! htop
    rw [top_unique htop,ENNReal.mul_top hc,←hshort] at lo
    exact hfin.not_ge lo
  · intro h
    exact (duration_finite μ (a := 0) le_rfl (hi.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h))).measure_univ_lt_top

end UV.ChargedBridge
