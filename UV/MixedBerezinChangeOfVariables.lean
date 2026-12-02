import UV.GrassmannBerezinIntegral
import UV.AuxiliaryGaussianFourier
import UV.BerezinianOrientation

/-! Both ordinary-block conventions for a finite graded change of variables.
The odd determinant is proved on the actual exterior algebra. A positive
real even-coordinate measure then gives |det E|⁻¹ det O. The oriented
even top form instead gives the signed inverse Berezinian. These theorems
do not equate those two conventions when the even orientation reverses. -/

noncomputable section
open MeasureTheory

namespace UV

def mixedBerezinIntegral (m n : ℕ)
    (F : EuclideanSpace ℝ (Fin m) → ExteriorAlgebra ℂ (Fin n → ℂ)) : ℂ :=
  ∫ x, berezinIntegral ℂ n (F x)

/-- The actual positive-measure substitution with an arbitrary complex
Grassmann polynomial at each even coordinate. The formula also includes
empty even or odd blocks. -/
theorem positive_even_mixed_berezin_change (m n : ℕ)
    (E : Matrix (Fin m) (Fin m) ℝ) (hE : E.det ≠ 0)
    (O : Matrix (Fin n) (Fin n) ℂ)
    (F : EuclideanSpace ℝ (Fin m) → ExteriorAlgebra ℂ (Fin n → ℂ)) :
    mixedBerezinIntegral m n (fun x =>
      oddCoordinateSubstitution ℂ n O (F (realMatrixEuclideanEquiv E hE x))) =
      ((|E.det|⁻¹ : ℝ) : ℂ) * O.det * mixedBerezinIntegral m n F := by
  unfold mixedBerezinIntegral
  simp_rw [berezin_integral_coordinate_substitution]
  rw [integral_const_mul, routing_complex_integral volume (realMatrixEuclideanEquiv E hE)
    (fun x => berezinIntegral ℂ n (F x)), realMatrixEuclideanEquiv_det, abs_inv]
  ring

/-- Integrability is transported, so the preceding identity applies as a
convergent integral whenever the original top coefficient is integrable. -/
theorem positive_even_mixed_berezin_integrable (m n : ℕ)
    (E : Matrix (Fin m) (Fin m) ℝ) (hE : E.det ≠ 0)
    (O : Matrix (Fin n) (Fin n) ℂ)
    (F : EuclideanSpace ℝ (Fin m) → ExteriorAlgebra ℂ (Fin n → ℂ))
    (hF : Integrable (fun x => berezinIntegral ℂ n (F x))) :
    Integrable (fun x => berezinIntegral ℂ n
      (oddCoordinateSubstitution ℂ n O (F (realMatrixEuclideanEquiv E hE x)))) := by
  simp_rw [berezin_integral_coordinate_substitution]
  apply Integrable.const_mul
  let e := realMatrixEuclideanEquiv E hE
  apply (integrable_map_equiv e.toHomeomorph.toMeasurableEquiv
    (fun x => berezinIntegral ℂ n (F x))).mp
  change Integrable (fun x => berezinIntegral ℂ n (F x)) (Measure.map e.toLinearMap volume)
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume e.toLinearEquiv.isUnit_det'.ne_zero]
  exact hF.smul_measure ENNReal.ofReal_ne_top

/-- The oriented even top form and the odd Berezin coefficient transform
with the signed inverse Berezinian. This is an algebraic volume-form law,
not a claim that a positive Lebesgue measure changes sign. -/
theorem oriented_block_berezin_volume (m n : ℕ)
    (E : Matrix (Fin m) (Fin m) ℝ) (O : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin m → (Fin m → ℝ)) (P : ExteriorAlgebra ℝ (Fin n → ℝ)) :
    (Pi.basisFun ℝ (Fin m)).det (Matrix.toLin' E⁻¹ ∘ v) *
      berezinIntegral ℝ n (oddCoordinateSubstitution ℝ n O P) =
      (ordinaryBlockBerezinian E O)⁻¹ *
        ((Pi.basisFun ℝ (Fin m)).det v * berezinIntegral ℝ n P) := by
  rw [Module.Basis.det_comp, LinearMap.det_toLin', Matrix.det_nonsing_inv,
    berezin_integral_coordinate_substitution, Ring.inverse_eq_inv]
  simp only [ordinaryBlockBerezinian, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem ordinary_block_conventions_positive (m n : ℕ)
    (E : Matrix (Fin m) (Fin m) ℝ) (O : Matrix (Fin n) (Fin n) ℝ)
    (hE : 0 < E.det) :
    |E.det|⁻¹ * O.det = (ordinaryBlockBerezinian E O)⁻¹ :=
  berezin_factor_of_positive_even_orientation E O hE

theorem ordinary_block_conventions_negative (m n : ℕ)
    (E : Matrix (Fin m) (Fin m) ℝ) (O : Matrix (Fin n) (Fin n) ℝ)
    (hE : E.det < 0) :
    |E.det|⁻¹ * O.det = -(ordinaryBlockBerezinian E O)⁻¹ :=
  berezin_factor_of_negative_even_orientation E O hE

end UV
