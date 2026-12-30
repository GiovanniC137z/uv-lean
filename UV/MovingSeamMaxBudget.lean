import UV.MovingSeamMaxAverage

/-! Sum the predictable estimates and absorb the running maximum. The stopping threshold appears only in an error term. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
variable {Ω : Type} [MeasurableSpace Ω]
namespace Grid
variable (G : Grid Ω) (D : Rule) (R : ℝ)
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {τ η F J ε T : ℝ} {σ : ℝ → ℝ}

theorem averaged_step (hR : 0 ≤ R) (hs : 2 ≤ s) (he : 0 < ε)
    (hT : 0 < T) (hτ : 0 < τ) (h : G.Costs D μ τ η F s J σ) {i : ℕ} (hi : i < G.N) :
    (∫ ω, G.account D R s (i+1) ω ∂μ) ≤
    (∫ ω, G.account D R s i ω ∂μ) +
      ((2 * quadratic s * τ / T) * G.chargePrice D R μ s ε T J + bill D R s ε η F) := by
  have hv := mul_le_mul_of_nonneg_left (G.charge_mean D R hR hs he hT h hi)
    (by have := quadratic_pos hs; positivity : 0 ≤ 2 * quadratic s * τ / T)
  refine (G.expected D R hR hs he h hi).trans ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  apply add_le_add _ le_rfl
  refine le_trans ?_ hv
  apply le_of_eq
  field_simp

theorem sum_bound (hR : 0 ≤ R) (hs : 2 ≤ s) (he : 0 < ε)
    (hT : 0 < T) (hτ : 0 < τ) (ht : G.N * τ = T) (h : G.Costs D μ τ η F s J σ) :
    G.endPrice D R μ s / 4 ≤
      2 * quadratic s * G.chargePrice D R μ s ε T J + G.N * bill D R s ε η F := by
  let per := (2 * quadratic s * τ / T) * G.chargePrice D R μ s ε T J + bill D R s ε η F
  have hh (i : ℕ) (hi : i ≤ G.N) :
      (∫ ω, G.account D R s i ω ∂μ) ≤ (i:ℝ)*per := by
    induction i with
    | zero => simp [account,peak,first,state,Rule.stop,reserve_initial hs]
    | succ i ih =>
      refine (G.averaged_step D R hR hs he hT hτ h hi).trans ?_
      rw [Nat.cast_succ,add_mul,one_mul]
      exact add_le_add (ih (Nat.le_of_succ_le hi)) le_rfl
  have hu := (G.moment_small D R hR hs).integrable μ
  have hu' := (G.account_small D R hR hs G.N).integrable μ
  unfold endPrice
  rw [← integral_div]
  refine (integral_mono (hu.div_const _) hu' (fun ω =>
    reserve_lower hs (G.peak_nonneg D R hR _ ω) (G.first D R G.N ω))).trans
      ((hh _ le_rfl).trans_eq ?_)
  unfold per
  rw [mul_add]
  congr 1
  field_simp
  linear_combination quadratic s * G.chargePrice D R μ s ε T J * ht

end Grid

end UV.MovingChargedDepth.Maximal
