import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

/-! The orientation distinction in a graded change of variables.
For an oriented Berezin volume the ordinary even/odd block factor is the
signed Berezinian.  For a positive real commuting measure, its even block
uses the absolute determinant.  A one-dimensional reflection is an exact
counterexample to treating the signed formula as an unsigned measure law.
-/

noncomputable section
open MeasureTheory Set

namespace UV

def ordinaryBlockBerezinian {m n : ℕ}
    (evenBlock : Matrix (Fin m) (Fin m) ℝ)
    (oddBlock : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  evenBlock.det / oddBlock.det

def positiveEvenBerezinFactor {m n : ℕ}
    (evenBlock : Matrix (Fin m) (Fin m) ℝ)
    (oddBlock : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  |evenBlock.det|⁻¹ * oddBlock.det

theorem berezin_factor_of_positive_even_orientation {m n : ℕ}
    (E : Matrix (Fin m) (Fin m) ℝ) (O : Matrix (Fin n) (Fin n) ℝ)
    (hE : 0 < E.det) :
    positiveEvenBerezinFactor E O = (ordinaryBlockBerezinian E O)⁻¹ := by
  simp only [positiveEvenBerezinFactor, ordinaryBlockBerezinian,
    abs_of_pos hE, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem berezin_factor_of_negative_even_orientation {m n : ℕ}
    (E : Matrix (Fin m) (Fin m) ℝ) (O : Matrix (Fin n) (Fin n) ℝ)
    (hE : E.det < 0) :
    positiveEvenBerezinFactor E O = -(ordinaryBlockBerezinian E O)⁻¹ := by
  simp only [positiveEvenBerezinFactor, ordinaryBlockBerezinian,
    abs_of_neg hE, inv_neg, div_eq_mul_inv, mul_inv_rev, inv_inv, neg_mul]
  ring

def reflectionEvenBlock : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => -1

def noOddBlock : Matrix (Fin 0) (Fin 0) ℝ := 1

theorem reflection_signed_berezinian :
    (ordinaryBlockBerezinian reflectionEvenBlock noOddBlock)⁻¹ = -1 := by
  norm_num [ordinaryBlockBerezinian, reflectionEvenBlock, noOddBlock, Matrix.det_fin_one]

theorem reflection_positive_measure_factor :
    positiveEvenBerezinFactor reflectionEvenBlock noOddBlock = 1 := by
  norm_num [positiveEvenBerezinFactor, reflectionEvenBlock, noOddBlock, Matrix.det_fin_one]

theorem reflection_preserves_real_measure :
    Measure.map (fun x : ℝ => -x) volume = volume :=
  Measure.map_neg_eq_self volume

def reflectionIntegralTest : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ => 1)

theorem reflectionIntegralTest_integral :
    (∫ x : ℝ, reflectionIntegralTest x) = 1 := by
  rw [reflectionIntegralTest, integral_indicator measurableSet_Icc]
  simp

/-- The actual reflected integral is one; the claimed signed measure
factor would give minus one.  This is a positive-Lebesgue-measure
counterexample, not a disproof of the oriented Berezin-volume formula. -/
theorem signed_berezinian_not_unsigned_change_of_variables :
    (∫ x : ℝ, reflectionIntegralTest (-x)) ≠
      (ordinaryBlockBerezinian reflectionEvenBlock noOddBlock)⁻¹ *
        (∫ x : ℝ, reflectionIntegralTest x) := by
  rw [integral_neg_eq_self, reflectionIntegralTest_integral, reflection_signed_berezinian]
  norm_num

end UV
