import UV.EditionExcMaxwell
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Orientation reversal and the positive potential for a real
fluctuating field. All duration integrals are nonnegative before
the first-moment bound, so the short-duration intensity can be infinite. -/
noncomputable section
namespace UV.ExcPotential
open MeasureTheory Set Real
open scoped ENNReal ComplexConjugate

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure A} [IsProbabilityMeasure ρ]

def wave (e x : ℝ) := Complex.exp ((↑(e*x):ℂ) * Complex.I)

theorem reversal {X : Ω → ℝ} (hm : Measurable X)
    (hr : μ.map X = μ.map (fun w => -X w)) (e : ℝ) :
    (1:ℂ) - (∫ w, wave e (X w) ∂μ) =
      (↑(∫ w, 1-cos (e*X w) ∂μ):ℂ) := by
  have hc : Continuous (wave e) := by unfold wave; fun_prop
  have hi : Integrable (fun w => wave e (X w)) μ := by
    apply (integrable_const (1:ℝ)).mono' ((hc.measurable.comp hm).aestronglyMeasurable)
    exact ae_of_all _ fun w => le_of_eq (Complex.norm_exp_ofReal_mul_I _)
  have hneg (x : ℝ) : wave e (-x) = conj (wave e x) := by
    simp [wave,←Complex.exp_conj]
  have h : (∫ w, wave e (X w) ∂μ) = conj (∫ w, wave e (X w) ∂μ) := by
    conv_lhs =>
      rw [←integral_map hm.aemeasurable hc.stronglyMeasurable.aestronglyMeasurable,
        hr,integral_map hm.neg.aemeasurable hc.stronglyMeasurable.aestronglyMeasurable]
    simp_rw [hneg]
    rw [integral_conj]
  have he : (∫ w, cos (e * X w) ∂μ) = (∫ w, wave e (X w) ∂μ).re := by
    simpa only [wave,RCLike.re_to_complex,Complex.exp_ofReal_mul_I_re] using integral_re hi
  have hj : Integrable (fun w => cos (e*X w)) μ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    exact ae_of_all _ fun w => abs_cos_le_one _
  rw [integral_sub (integrable_const _) hj,he]
  have him := congrArg Complex.im h
  rw [Complex.conj_im] at him
  simp only [integral_const,show μ.real univ = 1 by simp,one_smul,Complex.ofReal_sub,Complex.ofReal_one]
  apply congrArg (fun z : ℂ => 1-z)
  apply Complex.ext <;> simp; linarith

theorem quadratic (e x : ℝ) : 1 - cos (e*x) ≤ e^2/2 * x^2 := by
  have eq : cos (e*x) = cos (e*x/2)^2 - sin (e*x/2)^2 := by
    simpa only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.cos_two_mul' (e*x/2)
  have hs := sq_le_sq.mpr (Real.abs_sin_le_abs (x := e*x/2))
  nlinarith [Real.sin_sq_add_cos_sq (e*x/2)]

def potential (η : Measure ℝ) (μ : Measure Ω) (X : A → ℝ → Ω → ℝ)
    (e : ℝ) (a : A) :=
  ∫⁻ T, ∫⁻ w, ENNReal.ofReal (1-cos (e * X a T w)) ∂μ ∂η

omit [MeasurableSpace A] in
theorem orientation (η : Measure ℝ) (X : A → ℝ → Ω → ℝ)
    (hm : ∀ a t, Measurable (X a t))
    (hr : ∀ a t, μ.map (X a t) = μ.map (fun w => -X a t w)) (e : ℝ) (a : A) :
    (∫⁻ T, ENNReal.ofReal (1-(∫ w, wave e (X a T w) ∂μ)).re ∂η) =
      potential η μ X e a := by
  apply lintegral_congr
  intro T
  rw [reversal (hm a T) (hr a T) e,Complex.ofReal_re]
  apply ofReal_integral_eq_lintegral_ofReal
  · apply (integrable_const (2:ℝ)).mono'
      (((measurable_const.sub ((measurable_const.mul (hm a T)).cos))).aestronglyMeasurable)
    filter_upwards with w
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
    linarith [neg_one_le_cos (e*X a T w)]
  · exact ae_of_all _ fun _ => sub_nonneg.mpr (cos_le_one _)

end UV.ExcPotential
