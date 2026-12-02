import UV.Subordination
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The finite exponential-moment endpoint cannot have a holomorphic
continuation. A quadratic reparametrization turns the square-root cusp
into two incompatible one-sided derivatives. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace UV

theorem exponential_sqrt_cusp_no_differentiable_extension (μ b₀ : ℝ) :
    ¬ ∃ F : ℝ → ℝ, DifferentiableAt ℝ F b₀ ∧
      (∀ᶠ b : ℝ in 𝓝[<] b₀, F b = Real.exp (μ - Real.sqrt (b₀ - b))) := by
  rintro ⟨F, hF, he⟩
  have hinner : HasDerivAt (fun t : ℝ => b₀ - t ^ 2) 0 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).pow 2).const_sub b₀ using 1
    norm_num
  have hd : HasDerivAt (fun t : ℝ => F (b₀ - t ^ 2)) 0 0 := by
    have hD : HasDerivAt F (deriv F b₀) (b₀ - (0 : ℝ) ^ 2) := by
      simpa using hF.hasDerivAt
    simpa using hD.comp 0 hinner
  have hpath : Tendsto (fun t : ℝ => b₀ - t ^ 2) (𝓝[>] 0) (𝓝[<] b₀) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using hinner.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change b₀ - t ^ 2 < b₀
      nlinarith [sq_pos_of_pos (show 0 < t from ht)]
  have heq : (fun t : ℝ => F (b₀ - t ^ 2)) =ᶠ[𝓝[>] 0]
      (fun t : ℝ => Real.exp (μ - t)) := by
    filter_upwards [hpath.eventually he, self_mem_nhdsWithin] with t h ht
    rw [h, show b₀ - (b₀ - t ^ 2) = t ^ 2 by ring,
      Real.sqrt_sq (le_of_lt (show 0 < t from ht))]
  have hdE : HasDerivAt (fun t : ℝ => Real.exp (μ - t)) (-Real.exp μ) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).const_sub μ).exp using 1
    simp
  have he0 : F b₀ = Real.exp μ := by
    have hlimF := (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq
    have hlimE : Tendsto (fun t : ℝ => Real.exp (μ - t)) (𝓝[>] 0) (𝓝 (Real.exp μ)) := by
      simpa using hdE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using tendsto_nhds_unique hlimF hlimE
  have hdEzero : HasDerivWithinAt (fun t : ℝ => Real.exp (μ - t)) 0 (Ioi 0) 0 := by
    apply hd.hasDerivWithinAt.congr_of_eventuallyEq heq.symm
    simpa using he0.symm
  have hh := (hdEzero.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
    (hdE.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0))
  linarith [Real.exp_pos μ]

theorem exponential_sqrt_cusp_no_holomorphic_extension (μ b₀ : ℝ) :
    ¬ ∃ F : ℂ → ℂ, DifferentiableAt ℂ F (b₀ : ℂ) ∧
      (∀ᶠ b : ℝ in 𝓝[<] b₀,
        F (b : ℂ) = (Real.exp (μ - Real.sqrt (b₀ - b)) : ℂ)) := by
  rintro ⟨F, hF, he⟩
  apply exponential_sqrt_cusp_no_differentiable_extension μ b₀
  refine ⟨fun b => (F (b : ℂ)).re, hF.hasDerivAt.real_of_complex.differentiableAt, ?_⟩
  filter_upwards [he] with b hb
  simpa only [Complex.ofReal_re] using congrArg Complex.re hb

/-- The negative result is attached to the actual nonnegative integral,
including its previously established finite endpoint value. -/
theorem oqedExponentialMoment_no_holomorphic_endpoint (μ : ℝ) :
    ¬ ∃ F : ℂ → ℂ, DifferentiableAt ℂ F ((μ ^ 2 : ℝ) : ℂ) ∧
      (∀ᶠ b : ℝ in 𝓝[<] (μ ^ 2), F (b : ℂ) =
        (((∫⁻ τ : ℝ, ENNReal.ofReal (Real.exp (b * τ)) ∂oqedMeasure μ).toReal : ℝ) : ℂ)) := by
  rintro ⟨F, hF, he⟩
  apply exponential_sqrt_cusp_no_holomorphic_extension μ (μ ^ 2)
  refine ⟨F, hF, ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with b hb hblt
  rw [hb, oqedExponentialMoment_exact μ b (le_of_lt hblt),
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]

end UV
