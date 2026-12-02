import UV.AuxiliaryGaussianFourier

/-! The determinant and original imaginary-contour results in every
finite dimension, including the zero-dimensional auxiliary block. -/

noncomputable section
open MeasureTheory Matrix

namespace UV

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem normalized_auxiliary_gaussian_determinant_all_dimensions
    (A : Matrix J J ℝ) (hA : A.PosDef) :
    normalizedAuxiliaryGaussian A = (Real.sqrt A.det)⁻¹ := by
  rcases isEmpty_or_nonempty J with h | h
  · letI := h
    simp [normalizedAuxiliaryGaussian, volume_euclideanSpace_eq_dirac, Matrix.det_isEmpty]
  · letI := h
    exact normalized_auxiliary_gaussian_determinant A hA

theorem auxiliary_imaginary_gaussian_all_dimensions
    (H : Matrix J J ℝ) (hH : H.PosDef) {ζ : ℝ} (hζ : 0 < ζ)
    (F : EuclideanSpace ℝ J) :
    Integrable (auxiliaryImaginaryGaussian H ζ F) ∧
      ((((2 * Real.pi) ^ ((Fintype.card J : ℝ) / 2))⁻¹ : ℝ) : ℂ) *
        (∫ b, auxiliaryImaginaryGaussian H ζ F b) =
      ((Real.sqrt ((ζ • H).det))⁻¹ : ℂ) *
        Complex.exp (-((inner ℝ F ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) H F) /
          (2 * ζ) : ℝ) : ℂ)) := by
  refine ⟨(auxiliary_imaginary_gaussian_integral_ratio H hH hζ F).1, ?_⟩
  rcases isEmpty_or_nonempty J with h | h
  · letI := h
    have hF : F = 0 := Subsingleton.elim _ _
    simp [hF, auxiliaryImaginaryGaussian, volume_euclideanSpace_eq_dirac, Matrix.det_isEmpty]
  · letI := h
    exact auxiliary_imaginary_gaussian_determinant H hH hζ F

end UV
