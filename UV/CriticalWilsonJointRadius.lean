import UV.CriticalWilsonJointScale

/-! A polynomial reciprocal radius suffices for the relative Cauchy estimate. The scale has no dependence on the number of retained modes. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson.Simultaneous

set_option maxHeartbeats 1500000


open UV.WilsonCharge UV.ChargeGrowth
variable {σ K M : ℝ} {D : ℕ → ℝ}

theorem price_scale (hσ : 0 < σ) (h : σ ≤ 1) (hK : 0 ≤ K) (hD : ∀ k, 0 ≤ D k)
    (hM : 1 ≤ M) (n : ℕ) :
    ((1 + K/σ^3)*markScale (fun k => D k/σ^3 * M^k) n)^n ≤
      ((1+K)*markScale D n)^n * (σ^(6*n))⁻¹ * M^(n*n) := by
  have hp : 1 ≤ (σ^3)⁻¹ := (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hσ.le h)
  have hp' : 0 ≤ (σ^3)⁻¹ := zero_le_one.trans hp
  have ht : 1 + K/σ^3 ≤ (1+K)*(σ^3)⁻¹ := by
    rw [add_mul,one_mul,div_eq_mul_inv]
    exact add_le_add hp le_rfl
  have h' : markScale (fun k => D k/σ^3) n ≤ markScale D n * (σ^3)⁻¹ := by
    simp only [markScale,add_mul,one_mul,Finset.sum_mul,div_eq_mul_inv]
    exact add_le_add hp le_rfl
  have hM' := zero_le_one.trans hM
  have hm := mark_scale_rate (fun k => D k/σ^3) (fun k => div_nonneg (hD k) (by positivity)) hM n
  have hu : 0 ≤ markScale (fun k => D k/σ^3 * M^k) n :=
    zero_le_one.trans (marks_one n (fun k => mul_nonneg
      (div_nonneg (hD k) (by positivity)) (pow_nonneg hM' k)))
  apply le_trans (pow_le_pow_left₀ (mul_nonneg (by positivity) hu)
    (mul_le_mul ht (hm.trans (mul_le_mul_of_nonneg_right h' (pow_nonneg hM' _))) hu
      (mul_nonneg (by positivity) hp')) n)
  rw [show (1+K)*(σ^3)⁻¹*(markScale D n*(σ^3)⁻¹*M^n) =
      (1+K)*markScale D n*(σ^6)⁻¹*M^n by ring,mul_pow,mul_pow,inv_pow,←pow_mul,←pow_mul]

end UV.CriticalWilson.Simultaneous
