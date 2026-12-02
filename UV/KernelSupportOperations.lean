import UV.FiniteHeatMixture
import UV.Gap
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The actual measure operations in the kernel comparison discussion:
positive mixing preserves near-zero support, while translation or normalized
restriction creates a gap. Finite atomic profiles have entire continuations. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace UV

theorem positive_mixture_preserves_ungapped (ρ σ : Measure ℝ) {c : ℝ≥0∞}
    (hc : 0 < c) (hρ : ∀ δ : ℝ, 0 < δ → 0 < ρ (Iio δ)) :
    ∀ δ : ℝ, 0 < δ → 0 < (c • ρ + σ) (Iio δ) := by
  intro δ hδ
  rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  exact lt_of_lt_of_le (ENNReal.mul_pos hc.ne' (hρ δ hδ).ne') le_self_add

theorem positive_atom_mixture_preserves_ungapped (ρ : Measure ℝ)
    {c : ℝ≥0∞} (hc : 0 < c) (d : ℝ≥0∞) (τ : ℝ)
    (hρ : ∀ δ : ℝ, 0 < δ → 0 < ρ (Iio δ)) :
    ∀ δ : ℝ, 0 < δ → 0 < (c • ρ + d • Measure.dirac τ) (Iio δ) :=
  positive_mixture_preserves_ungapped ρ _ hc hρ

theorem positive_mixture_preserves_no_gap (ρ σ : Measure ℝ) {c : ℝ≥0∞}
    (hc : 0 < c) (hρ : ∀ δ : ℝ, 0 < δ → 0 < ρ (Ioo 0 δ)) :
    ∀ δ : ℝ, 0 < δ → 0 < (c • ρ + σ) (Ioo 0 δ) := by
  intro δ hδ
  rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  exact lt_of_lt_of_le (ENNReal.mul_pos hc.ne' (hρ δ hδ).ne') le_self_add

theorem positive_atom_mixture_preserves_no_gap (ρ : Measure ℝ)
    {c : ℝ≥0∞} (hc : 0 < c) (d : ℝ≥0∞) (τ : ℝ)
    (hρ : ∀ δ : ℝ, 0 < δ → 0 < ρ (Ioo 0 δ)) :
    ∀ δ : ℝ, 0 < δ → 0 < (c • ρ + d • Measure.dirac τ) (Ioo 0 δ) :=
  positive_mixture_preserves_no_gap ρ _ hc hρ

def translatedLineMeasure (ρ : Measure ℝ) (τstar : ℝ) : Measure ℝ :=
  ρ.map (fun τ => τstar + τ)

theorem translatedLineMeasure_gap (ρ : Measure ℝ) (τstar : ℝ)
    (hρ : ρ (Iio 0) = 0) : translatedLineMeasure ρ τstar (Iio τstar) = 0 := by
  rw [translatedLineMeasure, Measure.map_apply (by fun_prop) measurableSet_Iio]
  have hs : (fun τ : ℝ => τstar + τ) ⁻¹' Iio τstar = Iio 0 := by
    ext τ
    simp
  rw [hs, hρ]

theorem translatedLineMeasure_probability (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (τstar : ℝ) : IsProbabilityMeasure (translatedLineMeasure ρ τstar) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

theorem translatedLineMeasure_laplace (ρ : Measure ℝ) (τstar z : ℝ) :
    laplace (translatedLineMeasure ρ τstar) z =
      Real.exp (-τstar*z) * laplace ρ z := by
  rw [laplace, translatedLineMeasure, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [neg_add, add_mul, Real.exp_add]
  exact integral_const_mul _ _

theorem finite_nonnegative_laplace_integrable (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hρ : ρ (Iio 0) = 0) {z : ℝ} (hz : 0 ≤ z) :
    Integrable (fun τ : ℝ => Real.exp (-τ*z)) ρ := by
  have hs : ∀ᵐ τ : ℝ ∂ρ, 0 ≤ τ := by
    simpa only [ae_iff, not_le] using hρ
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [hs] with τ hτ
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

def truncatedLineMeasure (ρ : Measure ℝ) (τstar : ℝ) : Measure ℝ :=
  (ρ (Ici τstar))⁻¹ • ρ.restrict (Ici τstar)

theorem truncatedLineMeasure_probability (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {τstar : ℝ} (hρ : ρ (Ici τstar) ≠ 0) :
    IsProbabilityMeasure (truncatedLineMeasure ρ τstar) := by
  constructor
  simp only [truncatedLineMeasure, Measure.smul_apply, Measure.restrict_apply_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel hρ (measure_ne_top ρ _)

theorem truncatedLineMeasure_gap (ρ : Measure ℝ) (τstar : ℝ) :
    truncatedLineMeasure ρ τstar (Iio τstar) = 0 := by
  simp only [truncatedLineMeasure, Measure.smul_apply,
    Measure.restrict_apply measurableSet_Iio, smul_eq_mul]
  have hs : Iio τstar ∩ Ici τstar = ∅ := by
    ext τ
    simp only [mem_inter_iff, mem_Iio, mem_Ici, mem_empty_iff_false, iff_false]
    exact fun h => not_lt_of_ge h.2 h.1
  simp [hs]

theorem heatDirac_exponential_integrable (τ ε : ℝ) :
    Integrable (fun x : ℝ => Real.exp (ε*x)) (Measure.dirac τ) := by
  exact integrable_dirac (by finiteness)

theorem heatDirac_exponential_moment (τ ε : ℝ) :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (ε*x)) ∂Measure.dirac τ) =
      ENNReal.ofReal (Real.exp (ε*τ)) := by
  simp

theorem heatDirac_exponential_moment_finite (τ ε : ℝ) :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (ε*x)) ∂Measure.dirac τ) < ∞ := by
  rw [heatDirac_exponential_moment]
  exact ENNReal.ofReal_lt_top

variable {ι : Type*} [Fintype ι]

theorem finiteHeatMeasure_complex_integrable (w : ι → ℝ≥0) (τ : ι → ℝ)
    (f : ℝ → ℂ) : Integrable f (finiteHeatMeasure w τ) := by
  rw [finiteHeatMeasure, Measure.sum_fintype, integrable_finset_sum_measure]
  intro i _
  exact (integrable_dirac (by finiteness)).smul_measure ENNReal.coe_ne_top

theorem finiteHeatMeasure_complex_laplace (w : ι → ℝ≥0) (τ : ι → ℝ) (z : ℂ) :
    (∫ t : ℝ, Complex.exp (-(t : ℂ)*z) ∂finiteHeatMeasure w τ) =
      ∑ i, (w i : ℂ)*Complex.exp (-(τ i : ℂ)*z) := by
  unfold finiteHeatMeasure
  rw [integral_sum_measure (finiteHeatMeasure_complex_integrable w τ _)]
  simp [integral_smul_measure, integral_dirac, tsum_fintype, Complex.real_smul]

theorem finiteHeatMeasure_complex_laplace_entire (w : ι → ℝ≥0) (τ : ι → ℝ) :
    Differentiable ℂ (fun z : ℂ =>
      ∫ t : ℝ, Complex.exp (-(t : ℂ)*z) ∂finiteHeatMeasure w τ) := by
  simp_rw [finiteHeatMeasure_complex_laplace]
  fun_prop

theorem heatDirac_complex_laplace_entire (τ : ℝ) :
    Differentiable ℂ (fun z : ℂ =>
      ∫ t : ℝ, Complex.exp (-(t : ℂ)*z) ∂Measure.dirac τ) := by
  simp only [integral_dirac]
  fun_prop

end UV
