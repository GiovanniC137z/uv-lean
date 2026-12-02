import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.LinearAlgebra.Determinant

/-! Actual finite-dimensional Berezin integration on the exterior algebra.
The functional extracts the ordered top-degree coefficient, vanishes on
all other homogeneous degrees, and its change under an arbitrary linear
substitution is derived from the determinant. No odd Jacobian law is a
hypothesis. The coefficient ring may itself contain even nilpotents. -/

noncomputable section
open scoped BigOperators

namespace UV

variable (R : Type*) [CommRing R]

def berezinHomogeneousForm (n k : ℕ) :
    (Fin n → R) [⋀^Fin k]→ₗ[R] R := by
  by_cases h : k = n
  · subst k
    exact (Pi.basisFun R (Fin n)).det
  · exact 0

@[simp] theorem berezinHomogeneousForm_top (n : ℕ) :
    berezinHomogeneousForm R n n = (Pi.basisFun R (Fin n)).det := by
  simp [berezinHomogeneousForm]

theorem berezinHomogeneousForm_off (n k : ℕ) (hk : k ≠ n) :
    berezinHomogeneousForm R n k = 0 := by
  simp [berezinHomogeneousForm, hk]

def berezinIntegral (n : ℕ) : ExteriorAlgebra R (Fin n → R) →ₗ[R] R :=
  ExteriorAlgebra.liftAlternating (berezinHomogeneousForm R n)

theorem berezin_integral_homogeneous (n k : ℕ) (v : Fin k → (Fin n → R)) :
    berezinIntegral R n (ExteriorAlgebra.ιMulti R k v) = berezinHomogeneousForm R n k v :=
  ExteriorAlgebra.liftAlternating_apply_ιMulti _ _

theorem berezin_integral_ordered_top (n : ℕ) :
    berezinIntegral R n
      (ExteriorAlgebra.ιMulti R n (Pi.basisFun R (Fin n))) = 1 := by
  rw [berezin_integral_homogeneous, berezinHomogeneousForm_top, Module.Basis.det_self]

theorem berezin_integral_other_degree (n k : ℕ) (hk : k ≠ n)
    (v : Fin k → (Fin n → R)) :
    berezinIntegral R n (ExteriorAlgebra.ιMulti R k v) = 0 := by
  rw [berezin_integral_homogeneous, berezinHomogeneousForm_off R n k hk]
  rfl

theorem berezin_integral_linear_substitution (n : ℕ)
    (T : (Fin n → R) →ₗ[R] (Fin n → R)) (P : ExteriorAlgebra R (Fin n → R)) :
    berezinIntegral R n (ExteriorAlgebra.map T P) =
      LinearMap.det T * berezinIntegral R n P := by
  have hmap : (berezinIntegral R n).comp (ExteriorAlgebra.map T).toLinearMap =
      LinearMap.det T • berezinIntegral R n := by
    apply ExteriorAlgebra.lhom_ext
    intro k
    apply AlternatingMap.ext
    intro v
    change berezinIntegral R n (ExteriorAlgebra.map T (ExteriorAlgebra.ιMulti R k v)) =
      LinearMap.det T * berezinIntegral R n (ExteriorAlgebra.ιMulti R k v)
    rw [ExteriorAlgebra.map_apply_ιMulti, berezin_integral_homogeneous,
      berezin_integral_homogeneous]
    by_cases hk : k = n
    · subst k
      rw [berezinHomogeneousForm_top, Module.Basis.det_comp]
    · rw [berezinHomogeneousForm_off R n k hk]
      simp
  exact congrArg (fun f : ExteriorAlgebra R (Fin n → R) →ₗ[R] R => f P) hmap

theorem berezin_integral_matrix_substitution (n : ℕ) (T : Matrix (Fin n) (Fin n) R)
    (P : ExteriorAlgebra R (Fin n → R)) :
    berezinIntegral R n (ExteriorAlgebra.map (Matrix.toLin' T) P) =
      T.det * berezinIntegral R n P := by
  rw [berezin_integral_linear_substitution, LinearMap.det_toLin']

/-- The literal coordinate substitution theta^i ↦ sum_j T^i_j theta^j.
The transpose is necessary because exterior generators are coordinate
covectors, whereas `Matrix.toLin'` acts on column vectors. -/
def oddCoordinateSubstitution (n : ℕ) (T : Matrix (Fin n) (Fin n) R) :
    ExteriorAlgebra R (Fin n → R) →ₐ[R] ExteriorAlgebra R (Fin n → R) :=
  ExteriorAlgebra.map (Matrix.toLin' T.transpose)

theorem oddCoordinateSubstitution_generator (n : ℕ) (T : Matrix (Fin n) (Fin n) R)
    (i : Fin n) :
    oddCoordinateSubstitution R n T (ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) i)) =
      ∑ j : Fin n, T i j • ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) j) := by
  rw [oddCoordinateSubstitution, ExteriorAlgebra.map_apply_ι]
  have hv : Matrix.toLin' T.transpose (Pi.basisFun R (Fin n) i) =
      ∑ j : Fin n, T i j • Pi.basisFun R (Fin n) j := by
    ext k
    simp [Matrix.toLin'_apply, Pi.basisFun_apply, Pi.single_apply]
  rw [hv, map_sum]
  simp only [map_smul]

theorem berezin_integral_coordinate_substitution (n : ℕ) (T : Matrix (Fin n) (Fin n) R)
    (P : ExteriorAlgebra R (Fin n → R)) :
    berezinIntegral R n (oddCoordinateSubstitution R n T P) =
      T.det * berezinIntegral R n P := by
  rw [oddCoordinateSubstitution, berezin_integral_matrix_substitution, Matrix.det_transpose]

theorem berezin_integral_matrix_inverse_substitution (n : ℕ)
    (T : Matrix (Fin n) (Fin n) R) [Invertible T]
    (P : ExteriorAlgebra R (Fin n → R)) :
    berezinIntegral R n (ExteriorAlgebra.map (Matrix.toLin' (⅟T)) P) =
      (⅟T).det * berezinIntegral R n P :=
  berezin_integral_matrix_substitution R n (⅟T) P

end UV
