import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Exact elimination of the auxiliary B field.  The quadratic expression
is bilinear, as required before the imaginary Euclidean contour is chosen;
it is not silently replaced by a Hermitian expression on that contour. -/

noncomputable section

namespace UV

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def auxiliaryBAction (H : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (ζ : ℂ) (F B : V) : ℂ :=
  H B F - ζ / 2 * H B B

theorem auxiliary_B_completed_square
    (H : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (hsym : ∀ x y, H x y = H y x)
    {ζ : ℂ} (hζ : ζ ≠ 0) (F B : V) :
    auxiliaryBAction H ζ F B = H F F / (2 * ζ) -
      ζ / 2 * H (B - ζ⁻¹ • F) (B - ζ⁻¹ • F) := by
  simp only [auxiliaryBAction, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [hsym F B]
  field_simp
  ring

theorem auxiliary_B_stationary_elimination
    (H : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) (F : V) :
    auxiliaryBAction H ζ F (ζ⁻¹ • F) = H F F / (2 * ζ) := by
  simp only [auxiliaryBAction, map_smul, LinearMap.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- On the translated imaginary contour B=F/ζ+i b, the residual quadratic
form has the positive Euclidean sign.  This identity is exact for every
point on the specified contour. -/
theorem auxiliary_B_imaginary_contour
    (H : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (hsym : ∀ x y, H x y = H y x)
    {ζ : ℂ} (hζ : ζ ≠ 0) (F b : V) :
    auxiliaryBAction H ζ F (ζ⁻¹ • F + Complex.I • b) =
      H F F / (2 * ζ) + ζ / 2 * H b b := by
  rw [auxiliary_B_completed_square H hsym hζ]
  have hshift : ζ⁻¹ • F + Complex.I • b - ζ⁻¹ • F = Complex.I • b := by abel
  rw [hshift]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hi : Complex.I * (Complex.I * H b b) = -H b b := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  rw [hi, mul_neg, sub_neg_eq_add]

theorem auxiliary_B_contour_real_part_positive
    (H : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (hsym : ∀ x y, H x y = H y x)
    {ζ : ℝ} (hζ : 0 < ζ) (F b : V)
    (hH : 0 ≤ (H b b).re) :
    (H F F / (2 * (ζ : ℂ))).re ≤
      (auxiliaryBAction H ζ F ((ζ : ℂ)⁻¹ • F + Complex.I • b)).re := by
  rw [auxiliary_B_imaginary_contour H hsym (by exact_mod_cast ne_of_gt hζ)]
  simp only [Complex.add_re]
  have he : ((ζ : ℂ) / 2 * H b b).re = ζ / 2 * (H b b).re := by
    simp
  rw [he]
  apply le_add_of_nonneg_right
  exact mul_nonneg (div_nonneg hζ.le (by norm_num)) hH

end UV
