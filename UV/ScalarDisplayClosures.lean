import UV.KernelSupportOperations
import UV.AnalyticScalar
import UV.ScalarLaplace
import UV.GaussianExactDiscontinuity

/-! Literal scalar display closures: the actual heat-law concentration bound
and the two directed boundary values with the scalar symmetry factor. -/

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology ComplexConjugate

namespace UV

theorem probability_laplace_tail_bound (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    ρ.real (Ici δ) ≤ (1 - laplace ρ s) / (1 - Real.exp (-δ * s)) := by
  have hρ : ρ (Iio 0) = 0 := by simpa only [ae_iff, not_le] using hp
  have hi := finite_nonnegative_laplace_integrable ρ hρ hs.le
  have hnonneg : 0 ≤ᵐ[ρ] fun τ : ℝ => 1 - Real.exp (-τ * s) := by
    filter_upwards [hp] with τ hτ
    have he : Real.exp (-τ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    change 0 ≤ 1 - Real.exp (-τ * s)
    exact sub_nonneg.mpr he
  have hc : 0 < 1 - Real.exp (-δ * s) := by
    have he : Real.exp (-δ * s) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hevent : {τ : ℝ | 1 - Real.exp (-δ * s) ≤ 1 - Real.exp (-τ * s)} = Ici δ := by
    ext τ
    simp only [mem_setOf_eq, mem_Ici]
    constructor
    · intro h
      have he : Real.exp (-τ * s) ≤ Real.exp (-δ * s) := by linarith
      rw [Real.exp_le_exp] at he
      nlinarith
    · intro h
      have he : Real.exp (-τ * s) ≤ Real.exp (-δ * s) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith
  have h := mul_meas_ge_le_integral_of_nonneg hnonneg
    ((integrable_const (1 : ℝ)).sub hi) (1 - Real.exp (-δ * s))
  rw [hevent, integral_sub (integrable_const (1 : ℝ)) hi] at h
  have hcst : (∫ _ : ℝ, (1 : ℝ) ∂ρ) = 1 := by simp
  rw [hcst] at h
  apply (le_div_iff₀ hc).mpr
  simpa only [mul_comm, laplace] using h

theorem oqedHeatMeasure_tail_bound {a M s δ : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hs : 0 < s) (hδ : 0 < δ) :
    (oqedHeatMeasure a M).real (Ici δ) ≤
      (1 - kernel a M s) / (1 - Real.exp (-δ * s)) := by
  letI := oqedHeatMeasure_probability ha.le hM
  have hp : ∀ᵐ τ ∂oqedHeatMeasure a M, 0 ≤ τ := by
    rw [ae_iff]
    simpa only [not_le] using oqedHeatMeasure_no_negative ha M
  simpa only [oqedHeatMeasure_laplace ha.le hs.le] using
    probability_laplace_tail_bound (oqedHeatMeasure a M) hp hs hδ

theorem oqedHeatMeasure_tail_majorant_tendsto_zero (M s δ : ℝ) :
    Tendsto (fun a : ℝ => (1 - kernel a M s) / (1 - Real.exp (-δ * s)))
      (𝓝 0) (𝓝 0) := by
  have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝 0) (𝓝 1) := tendsto_const_nhds
  simpa using (h1.sub (kernel_tendsto_zero_depth M s)).div_const
    (1 - Real.exp (-δ * s))

theorem oqedHeatMeasure_tail_tendsto_zero {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 < δ) :
    Tendsto (fun a : ℝ => (oqedHeatMeasure a M).real (Ici δ))
      (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg) _
    ((oqedHeatMeasure_tail_majorant_tendsto_zero M 1 δ).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact oqedHeatMeasure_tail_bound ha hM (by norm_num) hδ


theorem standard_bubble_lower_boundary_tendsto {m s : ℝ}
    (hm : 0 < m) (hs : 0 ≤ s) :
    Tendsto (fun ε : ℝ => standardBubble m ((s : ℂ) - (ε : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (conj (standardBubbleUpperBoundary m s))) := by
  have h := Complex.continuous_conj.continuousAt.tendsto.comp
    (standard_bubble_upper_boundary_tendsto hm hs)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεpos : 0 < ε := hε
  have hz : (s : ℂ) + (ε : ℂ) * I ∈ bubbleCutDomain m := by
    right
    simpa using hεpos.ne'
  simpa only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    ← sub_eq_add_neg] using (standardBubble_conj hm hz).symm

theorem standard_bubble_boundary_discontinuity {m s : ℝ}
    (hm : 0 < m) (hs : 4 * m ^ 2 < s) :
    standardBubbleUpperBoundary m s - conj (standardBubbleUpperBoundary m s) =
      I * (standardBoundaryBeta m s : ℂ) / (8 * (Real.pi : ℂ)) := by
  calc
    _ = ((2 * (standardBubbleUpperBoundary m s).im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
      ring
    _ = _ := by
      rw [standard_bubble_upper_boundary_im hm hs]
      push_cast
      field_simp
      ring

theorem scalar_bubble_symmetry_factor_im {m s : ℝ}
    (hm : 0 < m) (hs : 4 * m ^ 2 < s) (lam : ℝ) :
    (((lam ^ 2 / 2 : ℝ) : ℂ) * standardBubbleUpperBoundary m s).im =
      lam ^ 2 * standardBoundaryBeta m s / (32 * Real.pi) := by
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [standard_bubble_upper_boundary_im hm hs]
  ring

theorem gaussian_bubble_symmetry_factor_im {m s : ℝ}
    (hm : 0 < m) (hs : 4 * m ^ 2 < s) (lam t : ℝ) :
    (((lam ^ 2 / 2 : ℝ) : ℂ) * gaussianBubbleUpperBoundary t m s).im =
      Real.exp (2 * t * m ^ 2) * (lam ^ 2 * standardBoundaryBeta m s / (32 * Real.pi)) := by
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [gaussian_bubble_upper_boundary_im hm hs]
  ring

end UV
