import UV.MovingSeamMaxBudget

/-! A uniform bound for the maximum up to a fixed stopping level, expressed in terms of the second and fourth moment errors. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
variable {Ω : Type} [MeasurableSpace Ω]
namespace Grid
variable (G : Grid Ω) (D : Rule) (R : ℝ)
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {τ η F J ε T : ℝ} {σ : ℝ → ℝ}

def principal (s : ℝ) := 16 * quadratic s * fee s

theorem principal_pos (hs : 2 ≤ s) : 0 < principal s :=
  mul_pos (mul_pos (by norm_num) (quadratic_pos hs)) (fee_pos hs)

theorem absorbed (hs : 2 ≤ s) (hx : 0 ≤ x) :
    2 * quadratic s * (x / gain s) ≤ x / 8 := by
  rw [←mul_div_assoc,div_le_div_iff₀ (gain_pos hs) (by norm_num)]
  have := mul_nonneg (quadratic_pos hs).le hx
  unfold gain
  linarith

theorem discrete (hR : 0 ≤ R) (hs : 2 ≤ s) (he : 0 < ε)
    (hT : 0 < T) (hτ : 0 < τ) (ht : G.N * τ = T) (h : G.Costs D μ τ η F s J σ) :
    G.endPrice D R μ s ≤ ε^s + principal s * (√T)^s * J + 8 * G.N * bill D R s ε η F := by
  have h1 := G.sum_bound D R hR hs he hT hτ ht h
  have h2 := absorbed hs (add_nonneg (by positivity : 0 ≤ ε^s)
    (G.endPrice_nn D R μ hR s))
  unfold chargePrice at h1
  unfold principal
  linarith only [h1,h2]

end Grid

end UV.MovingChargedDepth.Maximal
