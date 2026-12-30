import UV.MovingSeamMaxExpected

/-! Use the final stopped maximum for every predictable bracket term. Only the stationary one-time moment of the spatial derivative remains. -/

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

def endPrice (μ : Measure Ω) (s : ℝ) :=
  ∫ ω, (G.peak D R G.N ω)^s ∂μ

def chargePrice (μ : Measure Ω) (s ε T J : ℝ) :=
  (ε^s + G.endPrice D R μ s) / gain s + fee s * ((√T)^s * J)

theorem moment_small (hR : 0 ≤ R) (hs : 2 ≤ s) : Small (fun ω => (G.peak D R G.N ω)^s) :=
  (G.peak_small D R hR G.N).rpow_nn (by linarith) (G.peak_nonneg D R hR G.N)

theorem endPrice_nn (μ : Measure Ω) (hR : 0 ≤ R) (s : ℝ) : 0 ≤ G.endPrice D R μ s :=
  integral_nonneg (fun ω => Real.rpow_nonneg (G.peak_nonneg D R hR _ ω) s)

theorem charge_mean (hR : 0 ≤ R) (hs : 2 ≤ s) (he : 0 < ε)
    (hT : 0 < T) (h : G.Costs D μ τ η F s J σ) {i : ℕ} (hi : i < G.N) :
    T * (∫ ω, D.charge R s ε i (G.seq i ω) * (σ (G.atTime i ω))^2 ∂μ)
      ≤ G.chargePrice D R μ s ε T J := by
  have hu := (G.moment_small D R hR hs).integrable μ
  have hc := (small_charge D R hR hs he i).comp (G.m i)
  have hz := h.bounded.comp (G.at_m i)
  have hm := (hc.mul (hz.pow 2)).integrable μ
  have hv := (hz.rpow (by linarith : 0 ≤ s)).integrable μ
  have hl := (integrable_const (μ:=μ) (ε^s)).add'' hu
  have hq := (hv.const_mul ((√T)^s)).const_mul (fee s)
  have heq := integral_mono (hm.const_mul T) ((hl.div_const (gain s)).add'' hq)
    (fun ω => scaled_absorption hs hT he (G.peak_mono D R hi.le le_rfl ω)
      (G.peak_nonneg D R hR _ ω) (σ (G.atTime i ω)))
  rw [integral_const_mul,integral_add (hl.div_const _) hq,integral_div,
    integral_add (integrable_const _) hu,integral_const_mul,integral_const_mul,
    h.moment i hi,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at heq
  exact heq

end Grid

end UV.MovingChargedDepth.Maximal
