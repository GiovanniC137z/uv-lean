import UV.WeightedModeEvent

/-! Quantitative cost of suppressing a single transverse Gaussian mode. -/
noncomputable section
namespace UV.WeightedMode
open Real MeasureTheory ProbabilityTheory Set
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {W Y : Ω → ℝ} {η q : ℝ}

def coeff (q : ℝ) := 1/(2*(4:ℝ)^(1-1/q))

theorem cost (hY : MeasurePreserving Y μ (gaussianReal 0 1))
    (hq : 1<q) (hw : 0 ≤ᵐ[μ] W) (hi : MemLp W (ENNReal.ofReal q) μ)
    (hp : 0<∫ ω,W ω ∂μ) (hη : 0<η)
    (hm : (∫ ω,W ω*Y ω^2 ∂μ) = η*(∫ ω,W ω ∂μ)) :
    0<coeff q ∧ coeff q*η^(-(1-1/q)/2) ≤
      (∫ ω,W ω^q ∂μ)^(1/q)/(∫ ω,W ω ∂μ) := by
  have h := UV.LocalLaws.small_event μ W (HolderConjugate.conjExponent hq)
    hw hi (event Y η) (hY.measurable measurableSet_Icc)
  have hk : 0 ≤ 1-1/q := sub_nonneg.mpr ((div_le_one (by linarith : 0<q)).mpr hq.le)
  have hl : 0≤∫ ω,W ω^q ∂μ := integral_nonneg_of_ae (by
    filter_upwards [hw] with ω hω
    exact rpow_nonneg hω _)
  have hb := (weighted hY.measurable hw hp hη hm).trans (h.trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow measureReal_nonneg (prob hY hη) hk)
      (rpow_nonneg hl _)))
  rw [mul_rpow (by norm_num : (0:ℝ)≤4) (sqrt_nonneg _),sqrt_eq_rpow,←rpow_mul hη.le] at hb
  unfold coeff
  refine ⟨by positivity, ?_⟩
  rw [show -(1-1/q)/2=-(1/2*(1-1/q)) by ring,rpow_neg hη.le]
  have hq' : 0<q := by linarith
  rw [show 1-1/q=(q-1)/q by field_simp,show 1/2*((q-1)/q)=(q-1)/(2*q) by field_simp] at hb
  field_simp
  linarith

end UV.WeightedMode
