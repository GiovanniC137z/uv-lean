import UV.MovingSeamMaxVariance
import UV.MovingSeamMaxSigned

/-! The same positive excess controls every bounded nonnegative multiplier of the entire observed prefix. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {G : Grid Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : Kernel ℝ ℝ} [IsMarkovKernel K] {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {i : ℕ} {φ σ : ℝ → ℝ}
variable {τ η F A : ℝ}

theorem Predicts.variance (h : Predicts G μ K i) (hm : μ.map (G.atTime i) = ρ)
    (hφ : Small φ) (hσ : Small σ) (hv : Variation ρ (ρ ⊗ₘ K) φ σ τ η)
    {g : History → ℝ} (m : Measurable g) (ha : ∀ x, g x ∈ Icc (0:ℝ) A) :
    (∫ p, g (G.seq i p) * (innovation K φ (G.atTime i p) (G.atTime (i+1) p))^2 ∂μ) ≤
      2 * τ * (∫ p, g (G.seq i p) * (σ (G.atTime i p))^2 ∂μ) + A * η := by
  have hg := small_interval m ha
  have hj := ((hφ.innovation K).pow 2).average K
  have he := hφ.excess K hσ τ
  have hx := (he.map_value hm).trans_le (hv.excess_bound hφ hσ)
  have hy := hg.comp (G.m i)
  have h1 := (hy.mul (hj.comp (G.at_m i))).integrable μ
  have h2 := ((hy.mul ((hσ.pow 2).comp (G.at_m i))).integrable μ).const_mul (2*τ)
  have h3 := ((he.comp (G.at_m i)).integrable μ).const_mul A
  have hA := (ha 0).1.trans (ha 0).2
  refine (h.tested hg ((hφ.innovation K).pow 2)).trans_le
    ((integral_mono h1 (h2.add'' h3) ?_).trans ?_)
  · intro p
    let x := G.atTime i p
    have hz : (∫ y, (innovation K φ x y)^2 ∂K x) ≤ 2*τ*(σ x)^2 + excess K φ σ τ x :=
      (innov_sq hφ x).trans (sub_le_iff_le_add'.mp (le_max_left _ _))
    have h₁ := mul_le_mul_of_nonneg_left hz (ha (G.seq i p)).1
    have h₂ := mul_le_mul_of_nonneg_right (ha (G.seq i p)).2
      (show 0 ≤ excess K φ σ τ x from le_max_right _ _)
    change g (G.seq i p) * (∫ y, (innovation K φ x y)^2 ∂K x) ≤
      2*τ*(g (G.seq i p)*(σ x)^2) + A*excess K φ σ τ x
    linarith only [h₁,h₂]
  · rw [integral_add h2 h3,integral_const_mul,integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx hA)

end UV.MovingChargedDepth.Maximal
