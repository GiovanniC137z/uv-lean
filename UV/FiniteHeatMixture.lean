import UV.KernelMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Actual finite positive mixtures for `eq:heat-family` and
`eq:finite-mixture`, including the common positive support gap and all
inverse moments. Weights are nonnegative reals; normalization is stated
separately rather than built into a formal transform. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace UV

variable {ι : Type*} [Fintype ι]

def finiteHeatMeasure (w : ι → ℝ≥0) (τ : ι → ℝ) : Measure ℝ :=
  Measure.sum (fun i => (w i : ℝ≥0∞) • Measure.dirac (τ i))

theorem finiteHeatMeasure_apply (w : ι → ℝ≥0) (τ : ι → ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    finiteHeatMeasure w τ s = ∑ i, (w i : ℝ≥0∞) * s.indicator 1 (τ i) := by
  simp [finiteHeatMeasure, Measure.dirac_apply' _ hs, smul_eq_mul]

theorem finiteHeatMeasure_probability (w : ι → ℝ≥0) (τ : ι → ℝ)
    (hw : ∑ i, w i = 1) : IsProbabilityMeasure (finiteHeatMeasure w τ) := by
  constructor
  rw [finiteHeatMeasure_apply w τ MeasurableSet.univ]
  simpa only [indicator_univ, Pi.one_apply, mul_one, ← ENNReal.coe_finset_sum,
    ENNReal.coe_one] using congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) hw

theorem finiteHeatMeasure_gap (w : ι → ℝ≥0) (τ : ι → ℝ)
    {δ : ℝ} (hτ : ∀ i, δ ≤ τ i) : finiteHeatMeasure w τ (Iio δ) = 0 := by
  rw [finiteHeatMeasure_apply w τ measurableSet_Iio]
  apply Finset.sum_eq_zero
  intro i _
  have hi : τ i ∉ Iio δ := not_lt_of_ge (hτ i)
  simp [hi]

theorem finiteHeatMeasure_positive_gap [Nonempty ι] (w : ι → ℝ≥0) (τ : ι → ℝ)
    (hτ : ∀ i, 0 < τ i) : ∃ δ > 0, finiteHeatMeasure w τ (Iio δ) = 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ τ Finset.univ_nonempty
  exact ⟨τ i, hτ i, finiteHeatMeasure_gap w τ (fun j => hi j (Finset.mem_univ j))⟩

theorem finiteHeatMeasure_no_atom (w : ι → ℝ≥0) (τ : ι → ℝ)
    (hτ : ∀ i, 0 < τ i) : finiteHeatMeasure w τ {0} = 0 := by
  rw [finiteHeatMeasure_apply w τ (measurableSet_singleton 0)]
  apply Finset.sum_eq_zero
  intro i _
  rw [indicator_of_notMem (by simpa using (hτ i).ne'), mul_zero]

theorem finiteHeatMeasure_integrable (w : ι → ℝ≥0) (τ : ι → ℝ) (f : ℝ → ℝ) :
    Integrable f (finiteHeatMeasure w τ) := by
  rw [finiteHeatMeasure, Measure.sum_fintype, integrable_finset_sum_measure]
  intro i _
  exact (integrable_dirac (by finiteness)).smul_measure ENNReal.coe_ne_top

theorem finiteHeatMeasure_integral (w : ι → ℝ≥0) (τ : ι → ℝ) (f : ℝ → ℝ) :
    (∫ t, f t ∂finiteHeatMeasure w τ) = ∑ i, (w i : ℝ) * f (τ i) := by
  unfold finiteHeatMeasure
  rw [integral_sum_measure (finiteHeatMeasure_integrable w τ f)]
  simp [integral_smul_measure, integral_dirac, tsum_fintype]

theorem finiteHeatMeasure_laplace (w : ι → ℝ≥0) (τ : ι → ℝ) (z : ℝ) :
    laplace (finiteHeatMeasure w τ) z = ∑ i, (w i : ℝ) * Real.exp (-τ i * z) :=
  finiteHeatMeasure_integral w τ _

theorem finiteHeatMeasure_inverseMoment (w : ι → ℝ≥0) (τ : ι → ℝ)
    (hτ : ∀ i, 0 < τ i) (β : ℝ) :
    inverseMoment (finiteHeatMeasure w τ) β =
      ∑ i, (w i : ℝ≥0∞) * ENNReal.ofReal ((τ i) ^ (-β)) := by
  unfold inverseMoment finiteHeatMeasure
  rw [Measure.restrict_sum _ measurableSet_Ioi, lintegral_sum_measure]
  simp [Measure.restrict_smul, restrict_dirac, hτ, lintegral_smul_measure,
    lintegral_dirac, tsum_fintype]

theorem finiteHeatMeasure_inverseMoment_finite (w : ι → ℝ≥0) (τ : ι → ℝ)
    (hτ : ∀ i, 0 < τ i) (β : ℝ) :
    inverseMoment (finiteHeatMeasure w τ) β < ⊤ := by
  rw [finiteHeatMeasure_inverseMoment w τ hτ β]
  exact ENNReal.sum_lt_top.mpr (fun i _ =>
    ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)

theorem heatDirac_laplace (τ z : ℝ) :
    laplace (Measure.dirac τ) z = Real.exp (-τ * z) := by
  simp [laplace]

theorem heatDirac_inverseMoment {τ : ℝ} (hτ : 0 < τ) (β : ℝ) :
    inverseMoment (Measure.dirac τ) β = ENNReal.ofReal (τ ^ (-β)) := by
  simp [inverseMoment, restrict_dirac, hτ]

end UV
