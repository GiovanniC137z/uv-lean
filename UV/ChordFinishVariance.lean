import UV.ContinueRelativeSpectralResolvent
/-! Variance identity for arbitrary incoming spinors under equality of the averaged vector. -/
noncomputable section
open MeasureTheory
namespace UV.RelativeSpectrum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem relative_resolvent_variance [CompleteSpace H]
    {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {m : ℝ} (hm : 0 < m) (f y : H)
    {R : A → H} (hR : MemLp R 2 μ)
    (henergy : ∀ᵐ a ∂μ, (inner ℂ f (R a)).re = m * ‖R a‖^2)
    (hfree : (inner ℂ f y).re = m * ‖y‖^2) (hy : (∫ a, R a ∂μ) = y) :
    (∫ a, ‖R a-y‖^2 ∂μ) =
      m⁻¹ * (inner ℂ f (∫ a, R a ∂μ)).re - ‖y‖^2 ∧
      m⁻¹ * (inner ℂ f (∫ a, R a ∂μ)).re - ‖y‖^2 = 0 := by
  have hRi := hR.integrable one_le_two
  have hSq := (memLp_two_iff_integrable_sq_norm hR.aestronglyMeasurable).mp hR
  have hFy := hRi.const_inner (𝕜 := ℂ) y
  have hRe : Integrable (fun a => (inner ℂ y (R a)).re) μ := hFy.re
  have hre (a : A) : ‖R a-y‖^2 = ‖R a‖^2 - 2 * (inner ℂ y (R a)).re + ‖y‖^2 := by
    rw [@norm_sub_sq ℂ,inner_re_symm (𝕜 := ℂ) (R a) y]
    rfl
  simp_rw [hre]
  have hA := integral_add (hSq.sub (hRe.const_mul 2))
    (integrable_const (μ := μ) (‖y‖^2))
  simp only [Pi.sub_apply] at hA
  rw [hA,integral_sub hSq (hRe.const_mul 2),integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
  have hFred : (∫ a, (inner ℂ f (R a)).re ∂μ) = (∫ a, inner ℂ f (R a) ∂μ).re :=
    integral_re (hRi.const_inner (𝕜 := ℂ) f)
  have hYred : (∫ a, (inner ℂ y (R a)).re ∂μ) = (∫ a, inner ℂ y (R a) ∂μ).re :=
    integral_re hFy
  have hE : m * (∫ a, ‖R a‖^2 ∂μ) = (∫ a, inner ℂ f (R a) ∂μ).re := by
    rw [← integral_const_mul, ← hFred]
    exact integral_congr_ae (henergy.mono fun _ h => h.symm)
  have hS : (∫ a, ‖R a‖^2 ∂μ) = m⁻¹ * (∫ a, inner ℂ f (R a) ∂μ).re := by
    rw [← hE,← mul_assoc,inv_mul_cancel₀ hm.ne',one_mul]
  have hyy : (inner ℂ y y).re = ‖y‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
  rw [hS,hYred,integral_inner hRi y,integral_inner hRi f,hy,hfree,hyy,←mul_assoc,inv_mul_cancel₀ hm.ne',one_mul]
  constructor <;> ring

end UV.RelativeSpectrum
