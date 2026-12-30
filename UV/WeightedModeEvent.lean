import UV.LocalFinishPort
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The Gaussian event and its mass after weighting, allowing arbitrary dependence on other normal variables. -/
noncomputable section
namespace UV.WeightedMode
open Real MeasureTheory ProbabilityTheory Set
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {W Y : Ω → ℝ} {η : ℝ}

def event (Y : Ω → ℝ) (η : ℝ) := Y ⁻¹' Icc (-√(2*η)) (√(2*η))

theorem prob (hY : MeasurePreserving Y μ (gaussianReal 0 1)) (hη : 0<η) :
    μ.real (event Y η) ≤ 4*√η := by
  let d := √(2*η)
  have h : 0≤d := sqrt_nonneg _
  rw [Measure.real,event,hY.measure_preimage measurableSet_Icc.nullMeasurableSet,
    gaussianReal_apply_eq_integral 0 one_ne_zero,ENNReal.toReal_ofReal
      (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  refine le_trans (integral_mono ((integrable_gaussianPDFReal _ _).restrict)
    (integrableOn_const (s:=Icc (-d) d) (C:=(1:ℝ)) (hs:=measure_Icc_lt_top.ne)) ?_) ?_
  · intro x
    unfold gaussianPDFReal
    simp only [NNReal.coe_one,mul_one,sub_zero]
    apply mul_le_one₀ _ (exp_pos _).le (exp_le_one_iff.mpr (by exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    apply inv_le_one_of_one_le₀
    exact (le_sqrt (by norm_num) (by positivity)).mpr (by linarith [pi_gt_three])
  · rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith : -d≤d),smul_eq_mul,mul_one]
    nlinarith [show d≤2*√η by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt hη.le,show d^2=2*η by exact sq_sqrt (by positivity)]
      linarith]

theorem weighted (hY : Measurable Y) (hw : 0 ≤ᵐ[μ] W)
    (hp : 0<∫ ω,W ω ∂μ) (hη : 0<η)
    (hm : (∫ ω,W ω*Y ω^2 ∂μ) = η*(∫ ω,W ω ∂μ)) :
    (∫ ω,W ω ∂μ)/2 ≤ ∫ ω in event Y η,W ω ∂μ := by
  have hi : Integrable W μ := by
    by_contra hn
    exact hp.ne' (integral_undef hn)
  have hj : Integrable (fun ω => W ω*Y ω^2) μ := by
    by_contra hn
    rw [integral_undef hn] at hm
    exact (mul_pos hη hp).ne hm
  have hs : MeasurableSet (event Y η) := hY measurableSet_Icc
  have hc : (∫ ω in (event Y η)ᶜ,2*η*W ω ∂μ) ≤ ∫ ω,W ω*Y ω^2 ∂μ := by
    rw [← integral_indicator hs.compl]
    apply integral_mono_ae ((hi.const_mul _).indicator hs.compl) hj
    filter_upwards [hw] with ω h
    by_cases ho : ω∈(event Y η)ᶜ
    · rw [indicator_of_mem ho,mul_comm]
      apply mul_le_mul_of_nonneg_left _ h
      by_contra! hh
      exact ho (abs_le.mp (abs_le_sqrt hh.le))
    · rw [indicator_of_notMem ho]
      exact mul_nonneg h (sq_nonneg _)
  rw [integral_const_mul,hm,←integral_add_compl hs hi] at hc
  rw [←integral_add_compl hs hi]
  apply le_of_mul_le_mul_left _ hη
  linarith

end UV.WeightedMode
