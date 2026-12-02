import UV.StableLevyTruncations
import UV.NonnegativeLaplaceLimit
import UV.StableMeasureSupportGap
import UV.StablePositiveMomentRange
import UV.StableExponentialDivergence

/-! Existence of every positive stable representing measure, together with the
source moment and support conclusions for the constructed measure. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
namespace UV

theorem stretched_exponential_representing_measure {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ (Iio 0) = 0 ∧
      ∀ u : ℝ, 0 < u → laplace ρ u = exp (-(u ^ r)) := by
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp only [δ]; positivity
  let μ : ℕ → Measure ℝ≥0 := fun n => nnCompoundPoisson (stableLevyTruncationNN r (δ n))
  haveI (n : ℕ) : IsProbabilityMeasure (μ n) := by
    letI := stableLevyTruncationNN_finite hr hr1 (hδ n)
    exact nnCompoundPoisson_probability _
  apply nonnegative_laplace_limit_exists hr μ
  intro u hu
  exact stable_compound_laplace_tendsto hr hr1 hu hδ tendsto_one_div_add_atTop_nhds_zero_nat

theorem general_stable_law_source_conclusions {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ (Iio 0) = 0 ∧ ρ {0} = 0 ∧
      (∀ u : ℝ, 0 < u → laplace ρ u = exp (-(u ^ r))) ∧
      (∀ β : ℝ, 0 < β →
        inverseMoment ρ β = ENNReal.ofReal (Gamma (β / r) / (r * Gamma β)) ∧
          inverseMoment ρ β < ∞) ∧
      (∀ δ : ℝ, 0 < δ → 0 < ρ (Ioo 0 δ)) ∧
      (∀ p : ℝ, 0 < p → (stablePositiveMoment ρ p < ∞ ↔ p < r)) ∧
      (∀ b : ℝ, 0 < b → (∫⁻ τ : ℝ, ENNReal.ofReal (exp (b * τ)) ∂ρ) = ∞) := by
  obtain ⟨ρ, hρ, hneg, hrep⟩ := stretched_exponential_representing_measure hr hr1
  letI := hρ
  have hm := stretched_laplace_source_inverseMoments ρ hr hneg hrep
  refine ⟨ρ, hρ, hneg, hm.1, hrep, hm.2, ?_, ?_, ?_⟩
  · intro δ hδ
    exact stretched_laplace_no_positive_gap ρ hr hr1 hneg hrep hδ
  · intro p hp
    exact stretched_laplace_positiveMoment_iff ρ hp hr hr1 hneg hrep
  · intro b hb
    exact stretched_laplace_exponential_infinite ρ hr hr1 hb hneg hrep

end UV
