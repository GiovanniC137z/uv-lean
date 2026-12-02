import UV.GradedCotangentLift
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Ordered coefficient contractions under an even matrix field map.
All products of odd coefficients retain their order.  The scalar matrix
entries are central, and parity preservation is imposed entry by entry. -/

noncomputable section
open scoped BigOperators

namespace UV

variable {I R A : Type*} [Fintype I] [DecidableEq I]
  [CommRing R] [Ring A] [Algebra R A]

def evenScalarMatrixAction (T : Matrix I I R) (v : I → A) : I → A :=
  fun i => ∑ j, T i j • v j

def orderedCoefficientPairing (u v : I → A) : A := ∑ i, u i * v i

theorem evenScalarMatrixAction_one (v : I → A) :
    evenScalarMatrixAction (1 : Matrix I I R) v = v := by
  ext i
  simp [evenScalarMatrixAction, Matrix.one_apply]

omit [DecidableEq I] in
theorem evenScalarMatrixAction_mul (T U : Matrix I I R) (v : I → A) :
    evenScalarMatrixAction T (evenScalarMatrixAction U v) =
      evenScalarMatrixAction (T * U) v := by
  ext i
  simp only [evenScalarMatrixAction, Finset.smul_sum, smul_smul, Matrix.mul_apply,
    Finset.sum_smul]
  rw [Finset.sum_comm]

omit [DecidableEq I] in
theorem ordered_cotangent_pairing_matrix
    (T : Matrix I I R) (u v : I → A) :
    orderedCoefficientPairing (evenScalarMatrixAction T.transpose u) v =
      orderedCoefficientPairing u (evenScalarMatrixAction T v) := by
  simp only [orderedCoefficientPairing, evenScalarMatrixAction, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  rw [Finset.sum_comm]

omit [DecidableEq I] in
theorem ordered_cotangent_pairing_matrix_right
    (T : Matrix I I R) (u v : I → A) :
    orderedCoefficientPairing u (evenScalarMatrixAction T.transpose v) =
      orderedCoefficientPairing (evenScalarMatrixAction T u) v := by
  simpa only [Matrix.transpose_transpose] using
    (ordered_cotangent_pairing_matrix T.transpose u v).symm

theorem ordered_cotangent_pairing_invariant
    (T U : Matrix I I R) (hUT : U * T = 1) (u v : I → A) :
    orderedCoefficientPairing (evenScalarMatrixAction U.transpose u)
      (evenScalarMatrixAction T v) = orderedCoefficientPairing u v := by
  rw [ordered_cotangent_pairing_matrix, evenScalarMatrixAction_mul, hUT,
    evenScalarMatrixAction_one]

theorem ordered_cotangent_pairing_right_invariant
    (T U : Matrix I I R) (hUT : U * T = 1) (u v : I → A) :
    orderedCoefficientPairing (evenScalarMatrixAction T u)
      (evenScalarMatrixAction U.transpose v) = orderedCoefficientPairing u v := by
  rw [ordered_cotangent_pairing_matrix_right, evenScalarMatrixAction_mul, hUT,
    evenScalarMatrixAction_one]

/-- Both canonical products retain the source's right/left order.  The
identity is valid for noncommuting Grassmann coefficients. -/
theorem ordered_cotangent_antibracket_invariant
    (T U : Matrix I I R) (hUT : U * T = 1)
    (rightFieldF leftAntifieldG rightAntifieldF leftFieldG : I → A) :
    orderedCoefficientPairing (evenScalarMatrixAction U.transpose rightFieldF)
      (evenScalarMatrixAction T leftAntifieldG) -
      orderedCoefficientPairing (evenScalarMatrixAction T rightAntifieldF)
        (evenScalarMatrixAction U.transpose leftFieldG) =
    orderedCoefficientPairing rightFieldF leftAntifieldG -
      orderedCoefficientPairing rightAntifieldF leftFieldG := by
  rw [ordered_cotangent_pairing_invariant T U hUT,
    ordered_cotangent_pairing_right_invariant T U hUT]

end UV
