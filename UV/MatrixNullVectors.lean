import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Tactic

/-! The actual rank-one adjugate at a simple determinant zero. A nonzero
cofactor makes one replaced-row matrix invertible. This proves the entire
kernel is one dimensional and derives the left/right null-vector
factorization without a rank-one hypothesis. -/

noncomputable section
open Matrix
open scoped BigOperators Matrix

namespace UV

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A nonzero cofactor supplies a coordinate which determines every
right null vector. No dimension-of-kernel hypothesis is assumed. -/
theorem matrix_kernel_coordinate {A : Matrix n n ℂ} (hAdj : A.adjugate ≠ 0) :
    ∃ i : n, ∀ x : n → ℂ, A *ᵥ x = 0 → x i = 0 → x = 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, A.adjugate i j ≠ 0 := by
    by_contra h
    apply hAdj
    ext i j
    exact not_ne_iff.mp (not_exists.mp (not_exists.mp h i) j)
  let B := A.updateRow j (Pi.single i 1)
  have hB : B.det ≠ 0 := by simpa only [B, ← Matrix.adjugate_apply] using hij
  have hu : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hB)
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr hu
  refine ⟨i, fun x hx hxi => ?_⟩
  apply hi
  rw [Matrix.mulVec_zero]
  dsimp only [B]
  rw [Matrix.updateRow_mulVec, hx]
  simp [hxi]

/-- Every null vector is an explicitly determined multiple of any chosen
nonzero null vector, as soon as the adjugate is nonzero. -/
theorem matrix_kernel_span_null {A : Matrix n n ℂ} (hAdj : A.adjugate ≠ 0)
    {v : n → ℂ} (hv : A *ᵥ v = 0) (hvne : v ≠ 0) :
    ∃ i : n, v i ≠ 0 ∧ ∀ x : n → ℂ, A *ᵥ x = 0 → x = (x i / v i) • v := by
  obtain ⟨i, hi⟩ := matrix_kernel_coordinate hAdj
  have hvi : v i ≠ 0 := fun h => hvne (hi v hv h)
  refine ⟨i, hvi, fun x hx => ?_⟩
  apply sub_eq_zero.mp
  apply hi
  · simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, hx, hv, smul_zero, sub_self]
  · simp [hvi]

/-- The nonzero adjugate is a nonzero scalar multiple of the actual
right/left null-vector outer product. The row w is the represented left
functional; for a physical adjoint one takes w = conjugate(w_vector). -/
theorem matrix_adjugate_null_factorization {A : Matrix n n ℂ}
    (hdet : A.det = 0) (hAdj : A.adjugate ≠ 0)
    {v w : n → ℂ} (hv : A *ᵥ v = 0) (hw : w ᵥ* A = 0)
    (hvne : v ≠ 0) (hwne : w ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ A.adjugate = c • Matrix.vecMulVec v w := by
  obtain ⟨i, hvi, hspan⟩ := matrix_kernel_span_null hAdj hv hvne
  let row : n → ℂ := fun j => A.adjugate i j / v i
  have hcol (j : n) : A *ᵥ (fun k => A.adjugate k j) = 0 := by
    funext k
    have he := congrArg (fun M : Matrix n n ℂ => M k j) (Matrix.mul_adjugate A)
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, hdet, zero_smul,
      Matrix.zero_apply, Pi.zero_apply] using he
  have houter : A.adjugate = Matrix.vecMulVec v row := by
    ext k j
    have he := congrFun (hspan _ (hcol j)) k
    simpa [row, Matrix.vecMulVec, mul_comm] using he
  have hrow : row ᵥ* A = 0 := by
    funext j
    have he := congrArg (fun M : Matrix n n ℂ => M i j) (Matrix.adjugate_mul A)
    rw [houter] at he
    simp only [Matrix.mul_apply, Matrix.vecMulVec, Matrix.of_apply, hdet, zero_smul,
      Matrix.zero_apply] at he
    have hh : v i * (row ᵥ* A) j = 0 := by
      simpa only [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc] using he
    exact (mul_eq_zero.mp hh).resolve_left hvi
  have hAdjT : A.transpose.adjugate ≠ 0 := by
    rw [← Matrix.adjugate_transpose]
    intro h
    apply hAdj
    simpa using congrArg Matrix.transpose h
  have hwT : A.transpose *ᵥ w = 0 := by simpa only [Matrix.mulVec_transpose] using hw
  have hrowT : A.transpose *ᵥ row = 0 := by simpa only [Matrix.mulVec_transpose] using hrow
  obtain ⟨j, _, hj⟩ := matrix_kernel_span_null hAdjT hwT hwne
  have hroweq := hj row hrowT
  refine ⟨row j / w j, ?_, ?_⟩
  · intro hc
    apply hAdj
    have hrzero : row = 0 := hroweq.trans (by rw [hc]; exact zero_smul _ _)
    rw [houter, hrzero]
    ext k l
    simp [Matrix.vecMulVec]
  · calc
      A.adjugate = Matrix.vecMulVec v row := houter
      _ = Matrix.vecMulVec v ((row j / w j) • w) := congrArg (Matrix.vecMulVec v) hroweq
      _ = (row j / w j) • Matrix.vecMulVec v w := by
        ext k l
        simp only [Matrix.vecMulVec, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
        ring

omit [DecidableEq n] in
/-- The trace contraction of the literal outer product is the expected
left/right matrix element, with no conjugation imposed on the row. -/
theorem trace_vecMulVec_mul (v w : n → ℂ) (B : Matrix n n ℂ) :
    Matrix.trace (Matrix.vecMulVec v w * B) = w ⬝ᵥ (B *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec, Matrix.of_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Jacobi's trace contraction fixes the scalar in the null-vector
factorization. The normalized adjugate is therefore the exact source
rank-one residue, independent of either vector's normalization. -/
theorem matrix_adjugate_normalized_nullvectors {A B : Matrix n n ℂ}
    (hdet : A.det = 0) (hAdj : A.adjugate ≠ 0)
    {v w : n → ℂ} (hv : A *ᵥ v = 0) (hw : w ᵥ* A = 0)
    (hd : w ⬝ᵥ (B *ᵥ v) ≠ 0) :
    Matrix.trace (A.adjugate * B) ≠ 0 ∧
      (Matrix.trace (A.adjugate * B))⁻¹ • A.adjugate =
        (w ⬝ᵥ (B *ᵥ v))⁻¹ • Matrix.vecMulVec v w := by
  have hvne : v ≠ 0 := by intro h; apply hd; simp [h]
  have hwne : w ≠ 0 := by intro h; apply hd; simp [h]
  obtain ⟨c, hc, hfac⟩ := matrix_adjugate_null_factorization hdet hAdj hv hw hvne hwne
  have ht : Matrix.trace (A.adjugate * B) = c * (w ⬝ᵥ (B *ᵥ v)) := by
    rw [hfac, Matrix.smul_mul, Matrix.trace_smul, trace_vecMulVec_mul, smul_eq_mul]
  refine ⟨ht ▸ mul_ne_zero hc hd, ?_⟩
  rw [ht, hfac, smul_smul]
  congr 1
  field_simp

end UV
