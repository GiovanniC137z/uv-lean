import UV.MovingSeamMaxConditional

/-! Apply the one-step inequality against a probability measure, retaining the predictable multiplier of the bracket. -/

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

def bill (D : Rule) (R s ε η F : ℝ) :=
  quadratic s * (largest s ε (R+D.K) * η) + errorPrice s (R+D.K) ε * F

theorem small_charge (hR : 0 ≤ R) (hs : 2 ≤ s) (he : 0 < ε) (i : ℕ) :
    Small (D.charge R s ε i) := by
  refine ⟨D.charge_m R s ε i,largest s ε (R+D.K),fun h => ?_⟩
  have hh := D.charge_cap R hR hs he i h
  rw [abs_of_nonneg hh.1]
  exact hh.2

theorem expected (hR : 0 ≤ R) (hs : 2 ≤ s) (he : 0 < ε)
    (h : G.Costs D μ τ η F s J σ) {i : ℕ} (hi : i < G.N) :
    (∫ ω, G.account D R s (i+1) ω ∂μ) ≤
    (∫ ω, G.account D R s i ω ∂μ) +
      quadratic s * (2 * τ * ∫ ω, D.charge R s ε i (G.seq i ω) * (σ (G.atTime i ω))^2 ∂μ)
      + bill D R s ε η F := by
  have ha := (G.account_small D R hR hs i).integrable μ
  have hj := G.jump_small D i
  have hp := D.price_small R hR hs i
  have hb := ((hp.comp (G.m i)).mul hj).integrable μ
  have hc := ((((small_charge D R hR hs he i).comp (G.m i)).mul (hj.pow 2)).integrable μ).const_mul
    (quadratic s)
  have hd := ((hj.pow 4).integrable μ).const_mul (errorPrice s (R+D.K) ε)
  have hm := integral_mono ((G.account_small D R hR hs (i+1)).integrable μ)
    (((ha.add'' hb).add'' hc).add'' hd) (fun ω => G.account_step D R hR hs he hi ω)
  rw [integral_add ((ha.add'' hb).add'' hc) hd,integral_add (ha.add'' hb) hc,integral_add ha hb,
    h.centered i hi _ hp,integral_const_mul,integral_const_mul] at hm
  have hv := mul_le_mul_of_nonneg_left
    (h.variance i hi _ (D.charge_m R s ε i) _ (D.charge_cap R hR hs he i)) (quadratic_pos hs).le
  have hf := mul_le_mul_of_nonneg_left (h.fourth i hi)
    (errorPrice_nn hs (add_nonneg hR D.pos) ε)
  unfold bill
  linarith only [hm,hv,hf]

end Grid

end UV.MovingChargedDepth.Maximal
