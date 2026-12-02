import UV.AuxiliaryGaussianDeterminant
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! The original imaginary auxiliary-field contour, evaluated as an actual
absolutely integrable Fourier Gaussian.  No contour translation is used.
The determinant factor survives with the prescribed coefficient-measure
normalization. -/

noncomputable section
open MeasureTheory Matrix
open scoped RealInnerProductSpace

namespace UV

theorem auxiliary_B_original_imaginary_action
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (ζ : ℂ) (F b : V) :
    auxiliaryBAction H ζ F (Complex.I • b) =
      Complex.I * H b F + ζ / 2 * H b b := by
  simp only [auxiliaryBAction, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hi : Complex.I * (Complex.I * H b b) = -H b b := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  rw [hi, mul_neg, sub_neg_eq_add]

theorem routing_complex_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (e : E ≃L[ℝ] E) (g : E → ℂ) :
    (∫ x, g (e x) ∂μ) =
      ((|(LinearMap.det e.toLinearMap)⁻¹| : ℝ) : ℂ) * ∫ y, g y ∂μ := by
  have hdet : LinearMap.det e.toLinearMap ≠ 0 := e.toLinearEquiv.isUnit_det'.ne_zero
  have he := integral_map_equiv (μ := μ) e.toHomeomorph.toMeasurableEquiv g
  change (∫ y, g y ∂Measure.map e.toLinearMap μ) = (∫ x, g (e x) ∂μ) at he
  rw [← he, Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), Complex.real_smul]

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem real_matrix_factor_inner (B : Matrix J J ℝ) (x y : EuclideanSpace ℝ J) :
    inner ℝ ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) B x)
        ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) B y) =
      inner ℝ x ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) (B.transpose * B) y) := by
  have hb : ContinuousLinearMap.adjoint ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) B) =
      (Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) B.transpose := by
    change star ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) B) = _
    rw [← map_star]
    congr 1
  rw [← ContinuousLinearMap.adjoint_inner_right, hb,
    ← ContinuousLinearMap.mul_apply, ← map_mul]

def auxiliaryImaginaryGaussian (H : Matrix J J ℝ) (ζ : ℝ) (F b : EuclideanSpace ℝ J) : ℂ :=
  Complex.exp (-((ζ / 2 * inner ℝ b ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) H b) : ℝ) : ℂ) -
    Complex.I * (inner ℝ b ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) H F) : ℝ))

theorem auxiliary_imaginary_gaussian_integral_ratio
    (H : Matrix J J ℝ) (hH : H.PosDef) {ζ : ℝ} (hζ : 0 < ζ)
    (F : EuclideanSpace ℝ J) :
    Integrable (auxiliaryImaginaryGaussian H ζ F) ∧
    (∫ b, auxiliaryImaginaryGaussian H ζ F b) =
      (∫ b, auxiliaryImaginaryGaussian H ζ 0 b) *
        Complex.exp (-((inner ℝ F ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) H F) /
          (2 * ζ) : ℝ) : ℂ)) := by
  obtain ⟨B, hB, hfactor⟩ := positive_real_matrix_factor ((ζ / 2) • H)
    (hH.smul (div_pos hζ (by norm_num)))
  let e := realMatrixEuclideanEquiv B hB
  let c : ℂ := -(2 * Complex.I / (ζ : ℂ))
  have hζc : (ζ : ℂ) ≠ 0 := by exact_mod_cast hζ.ne'
  have hi (x y : EuclideanSpace ℝ J) :
      inner ℝ (e x) (e y) = ζ / 2 * inner ℝ x ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) H y) := by
    change inner ℝ ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) B x)
      ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) B y) = _
    rw [real_matrix_factor_inner, ← hfactor, map_smul]
    exact inner_smul_right (𝕜 := ℝ) x ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) H y) (ζ / 2)
  have hn (x : EuclideanSpace ℝ J) :
      ‖e x‖ ^ 2 = ζ / 2 * inner ℝ x ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) H x) := by
    rw [← real_inner_self_eq_norm_sq, hi]
  have hpoint (x : EuclideanSpace ℝ J) :
      auxiliaryImaginaryGaussian H ζ F x =
        Complex.exp (-(1 : ℂ) * (‖e x‖ : ℂ) ^ 2 + c * (inner ℝ (e F) (e x) : ℝ)) := by
    unfold auxiliaryImaginaryGaussian
    congr 1
    rw [real_inner_comm (e x) (e F), hi, ← Complex.ofReal_pow, hn]
    dsimp only [c]
    push_cast
    field_simp [hζc]
    ring
  have hzero (x : EuclideanSpace ℝ J) :
      auxiliaryImaginaryGaussian H ζ 0 x =
        Complex.exp (-(1 : ℂ) * (‖e x‖ : ℂ) ^ 2) := by
    unfold auxiliaryImaginaryGaussian
    simp only [map_zero, inner_zero_right, Complex.ofReal_zero, mul_zero, sub_zero]
    rw [← Complex.ofReal_pow, hn]
    push_cast
    ring_nf
  have hphase : c ^ 2 * (‖e F‖ : ℂ) ^ 2 / (4 * 1) =
      -((inner ℝ F ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) H F) / (2 * ζ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, hn]
    dsimp only [c]
    push_cast
    field_simp [hζc]
    simp [Complex.I_sq]
    ring
  have hbase := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (1 : ℂ)) (by norm_num) c (e F)
  have hroute := routing_integrable volume e 0 hbase
  constructor
  · simpa only [add_zero, ← hpoint] using hroute
  · simp_rw [hpoint, hzero]
    rw [routing_complex_integral volume e
        (fun v => Complex.exp (-(1 : ℂ) * (‖v‖ : ℂ) ^ 2 + c * (inner ℝ (e F) v : ℝ))),
      routing_complex_integral volume e (fun v => Complex.exp (-(1 : ℂ) * (‖v‖ : ℂ) ^ 2)),
      GaussianFourier.integral_cexp_neg_mul_sq_norm_add (b := (1 : ℂ)) (by norm_num),
      GaussianFourier.integral_cexp_neg_mul_sq_norm (b := (1 : ℂ)) (by norm_num), hphase]
    ring

/-- Actual integration on B=i b gives the effective positive gauge-fixing
coefficient and the retained determinant, with no shifted-contour premise. -/
theorem auxiliary_imaginary_gaussian_determinant [Nonempty J]
    (H : Matrix J J ℝ) (hH : H.PosDef) {ζ : ℝ} (hζ : 0 < ζ)
    (F : EuclideanSpace ℝ J) :
    ((((2 * Real.pi) ^ ((Fintype.card J : ℝ) / 2))⁻¹ : ℝ) : ℂ) *
        (∫ b, auxiliaryImaginaryGaussian H ζ F b) =
      ((Real.sqrt ((ζ • H).det))⁻¹ : ℂ) *
        Complex.exp (-((inner ℝ F ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) H F) /
          (2 * ζ) : ℝ) : ℂ)) := by
  rw [(auxiliary_imaginary_gaussian_integral_ratio H hH hζ F).2, ← mul_assoc]
  congr 1
  have hpoint (b : EuclideanSpace ℝ J) : auxiliaryImaginaryGaussian H ζ 0 b =
      (Real.exp (-((1 / 2 : ℝ) * inner ℝ b
        ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) (ζ • H) b))) : ℂ) := by
    rw [auxiliaryImaginaryGaussian]
    simp only [map_zero, inner_zero_right, Complex.ofReal_zero, mul_zero, sub_zero]
    rw [Complex.ofReal_exp, map_smul]
    simp only [ContinuousLinearMap.smul_apply, inner_smul_right]
    congr 1
    push_cast
    ring
  simp_rw [hpoint]
  rw [integral_complex_ofReal]
  simpa only [normalizedAuxiliaryGaussian, Complex.ofReal_mul, Complex.ofReal_inv] using
    congrArg (fun r : ℝ => (r : ℂ)) (auxiliary_gauge_gaussian_determinant H hH hζ)

end UV
