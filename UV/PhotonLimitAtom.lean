import UV.PhotonLimitSquared

/-! Testing the Abel transform at zero recovers exactly the mass of a constant component. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral


theorem inv_value {c:ℝ} (p:0<c):value 0 c=c⁻¹:=by
  unfold value
  field_simp
  ring

theorem atom (μ:Measure ℝ) [IsFiniteMeasure μ] (s:∀ᵐ E ∂μ,0≤E):
    Tendsto (fun n=>gap n*∫ E,value 0 (E+gap n) ∂μ) atTop (𝓝 (μ.real {0})):=by
  simp_rw [←integral_const_mul]
  have e:(∫ E,({0}:Set ℝ).indicator (fun _=>1:ℝ→ℝ) E ∂μ)=μ.real {0}:=by
    rw [integral_indicator (measurableSet_singleton _),setIntegral_const,smul_eq_mul,mul_one]
  rw [←e]
  apply tendsto_integral_of_dominated_convergence (fun _=>1)
  · intro n;apply Measurable.aestronglyMeasurable;unfold value;fun_prop
  · exact integrable_const _
  · intro n
    filter_upwards [s] with E b
    have :=gap_pos n
    rw [inv_value (by positivity),←div_eq_mul_inv,Real.norm_of_nonneg (by positivity),
      div_le_one (by positivity)]
    linarith
  filter_upwards [s] with E b
  simp_rw [fun n=>inv_value (add_pos_of_nonneg_of_pos b (gap_pos n))]
  rcases b.eq_or_lt with rfl|v
  · simp [fun n=>mul_inv_cancel₀ (gap_pos n).ne']
  rw [indicator_of_notMem (show E∉({0}:Set ℝ) from v.ne')]
  simpa using gaps.mul ((gaps.const_add E).inv₀ (by linarith))

end Spectral
end UV.PhotonLimit
