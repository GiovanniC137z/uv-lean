import UV.PositiveMatrixGaussian
import UV.AuxiliaryGaussianSquare
import UV.CarrierStructure

/-! The determinant retained by the finite auxiliary Gaussian, with the
ordinary (2π)^(-N/2) real coefficient-measure normalization made explicit.
The two branch factors and their logarithms reconstruct in the central
idempotents. -/

noncomputable section
open MeasureTheory Matrix
open scoped BigOperators

namespace UV

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

def normalizedAuxiliaryGaussian (A : Matrix J J ℝ) : ℝ :=
  ((2 * Real.pi) ^ ((Fintype.card J : ℝ) / 2))⁻¹ *
    ∫ x : EuclideanSpace ℝ J,
      Real.exp (-((1 / 2 : ℝ) * inner ℝ x ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A x)))

theorem normalized_auxiliary_gaussian_determinant
    (A : Matrix J J ℝ) (hA : A.PosDef) :
    normalizedAuxiliaryGaussian A = (Real.sqrt A.det)⁻¹ := by
  have hhalf : ((1 / 2 : ℝ) • A).PosDef := hA.smul (by norm_num : (0 : ℝ) < 1 / 2)
  have hi := positive_real_matrix_gaussian_integral ((1 / 2 : ℝ) • A) hhalf 0
  have hmap (x : EuclideanSpace ℝ J) :
      inner ℝ x ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) ((1 / 2 : ℝ) • A) x) =
        (1 / 2 : ℝ) * inner ℝ x ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A x) := by
    rw [map_smul]
    change inner ℝ x ((1 / 2 : ℝ) • ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A x)) = _
    exact inner_smul_right (𝕜 := ℝ) x ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A x) (1 / 2)
  simp only [add_zero, hmap] at hi
  have hdet : Real.sqrt (((1 / 2 : ℝ) • A).det) =
      (1 / 2 : ℝ) ^ ((Fintype.card J : ℝ) / 2) * Real.sqrt A.det := by
    rw [Matrix.det_smul, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 2
    ring
  have hp : (2 * Real.pi) ^ ((Fintype.card J : ℝ) / 2) *
      (1 / 2 : ℝ) ^ ((Fintype.card J : ℝ) / 2) =
        Real.pi ^ ((Fintype.card J : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    ring
  rw [normalizedAuxiliaryGaussian, hi, hdet, ← hp]
  have h2 : (2 * Real.pi) ^ ((Fintype.card J : ℝ) / 2) ≠ 0 := by positivity
  have hh : (1 / 2 : ℝ) ^ ((Fintype.card J : ℝ) / 2) ≠ 0 := by positivity
  have hsqrt : Real.sqrt A.det ≠ 0 := (Real.sqrt_pos.mpr hA.det_pos).ne'
  field_simp

theorem auxiliary_gauge_gaussian_determinant
    (H : Matrix J J ℝ) (hH : H.PosDef) {ζ : ℝ} (hζ : 0 < ζ) :
    normalizedAuxiliaryGaussian (ζ • H) = (Real.sqrt ((ζ • H).det))⁻¹ :=
  normalized_auxiliary_gaussian_determinant (ζ • H) (hH.smul hζ)

theorem auxiliary_gaussian_factor_positive
    (A : Matrix J J ℝ) (hA : A.PosDef) :
    0 < normalizedAuxiliaryGaussian A := by
  rw [normalized_auxiliary_gaussian_determinant A hA]
  exact inv_pos.mpr (Real.sqrt_pos.mpr hA.det_pos)

/-- The branch determinants belong to the same carrier through its two
central characters.  Scalar multiplication by the carrier generator is
not the determinant construction. -/
theorem auxiliary_gaussian_character_reconstruction
    (Aplus Aminus : Matrix J J ℝ) (hplus : Aplus.PosDef) (hminus : Aminus.PosDef) :
    Carrier.quotientCharacterEquiv.symm
      ((normalizedAuxiliaryGaussian Aplus : ℂ), (normalizedAuxiliaryGaussian Aminus : ℂ)) =
    Carrier.projectorPlus * Carrier.quotientCharacterEquiv.symm
      (((Real.sqrt Aplus.det)⁻¹ : ℂ), ((Real.sqrt Aplus.det)⁻¹ : ℂ)) +
    Carrier.projectorMinus * Carrier.quotientCharacterEquiv.symm
      (((Real.sqrt Aminus.det)⁻¹ : ℂ), ((Real.sqrt Aminus.det)⁻¹ : ℂ)) := by
  apply Carrier.quotientCharacterEquiv.injective
  simp only [map_add, map_mul, Carrier.projectorPlus, Carrier.projectorMinus,
    AlgEquiv.apply_symm_apply]
  ext <;> simp [normalized_auxiliary_gaussian_determinant, hplus, hminus]

omit [Nonempty J] in
theorem auxiliary_gaussian_log_character_reconstruction (plusLog minusLog : ℂ) :
    Carrier.quotientCharacterEquiv.symm (plusLog, minusLog) =
      Carrier.projectorPlus * Carrier.quotientCharacterEquiv.symm (plusLog, plusLog) +
      Carrier.projectorMinus * Carrier.quotientCharacterEquiv.symm (minusLog, minusLog) := by
  apply Carrier.quotientCharacterEquiv.injective
  simp only [map_add, map_mul, Carrier.projectorPlus, Carrier.projectorMinus,
    AlgEquiv.apply_symm_apply]
  ext <;> simp

omit [Nonempty J] in
theorem auxiliary_scalar_factor_not_carrier_odd :
    ((1 / 2 : ℂ), (1 / 2 : ℂ)) ≠
      Carrier.generator * ((1 / 2 : ℂ), (1 / 2 : ℂ)) := by
  intro h
  have hs := congrArg Prod.snd h
  norm_num [Carrier.generator] at hs

end UV
