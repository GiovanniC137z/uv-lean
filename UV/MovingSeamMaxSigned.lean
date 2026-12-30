import UV.MovingSeamMaxInnovation

/-! Prefix tests can be separated from the conditional mean, and pair tests use the stationary two-point law. -/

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

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] in
theorem Small.map_value {g : ℝ → ℝ} (h : Small g) (hm : μ.map (G.atTime i) = ρ) :
    (∫ p, g (G.atTime i p) ∂μ) = ∫ x, g x ∂ρ := by
  rw [←hm,integral_map (G.at_m i).aemeasurable h.m.aestronglyMeasurable]

theorem Predicts.tested (h : Predicts G μ K i) {g : History → ℝ} (hg : Small g)
    {H : ℝ × ℝ → ℝ} (hH : Small H) :
    (∫ p, g (G.seq i p) * H (G.atTime i p,G.atTime (i+1) p) ∂μ) =
      ∫ p, g (G.seq i p) * average K H (G.atTime i p) ∂μ := by
  have hh : Small (fun q : History × ℝ => g q.1 * H (q.1 0,q.2)) :=
    (hg.comp measurable_fst).mul (hH.comp (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd))
  have he := h.signed hh
  simp_rw [integral_const_mul] at he
  exact he

theorem Predicts.stationary (h : Predicts G μ K i) (hm : μ.map (G.atTime i) = ρ)
    {H : ℝ × ℝ → ℝ} (hH : Small H) :
    (∫ p, H (G.atTime i p,G.atTime (i+1) p) ∂μ) = ∫ q, H q ∂ρ ⊗ₘ K := by
  have hh : Small (fun q : History × ℝ => H (q.1 0,q.2)) :=
    hH.comp (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd)
  exact (h.signed hh).trans (mean_pair hm hH)

theorem Predicts.centered (h : Predicts G μ K i) (hφ : Small φ)
    {g : History → ℝ} (hg : Small g) :
    (∫ p, g (G.seq i p) * innovation K φ (G.atTime i p) (G.atTime (i+1) p) ∂μ) = 0 := by
  have he := h.tested hg (hφ.innovation K)
  simp only [average,Function.uncurry,innov_zero hφ,mul_zero,integral_zero] at he
  exact he

end UV.MovingChargedDepth.Maximal
