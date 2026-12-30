import UV.ContinuePinnedNormalForest
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Two triangular factorizations of the same mixed matrix avoid assuming that
the compressed metric has already been proved invertible. -/
noncomputable section
open Matrix
open scoped Matrix
namespace UV.Circulation
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "E" => I ⊕ J

omit [DecidableEq I] [DecidableEq J] in
theorem stack (A : Matrix I (E) ℝ) (B : Matrix J (E) ℝ)
    (C : Matrix (E) I ℝ) (D : Matrix (E) J ℝ) :
    fromRows A B * fromCols C D = fromBlocks (A*C) (A*D) (B*C) (B*D) := by
  rw [fromRows_mul,mul_fromCols,mul_fromCols]
  ext i j
  cases i <;> cases j <;> rfl

def energy (M : Matrix (E) (E) ℝ) (C : Matrix (E) J ℝ) := Cᵀ*M⁻¹*C

theorem minor (A : Matrix I I ℝ) (G : Matrix I J ℝ) (F : Matrix I J ℝ)
    (ha : A.det^2=1) (M : Matrix (E) (E) ℝ) (hm : IsUnit M.det)
    (hc : fromCols A G * fromRows F (1 : Matrix J J ℝ)=0) :
    let B := fromCols A G
    let C := fromRows F (1 : Matrix J J ℝ)
    (energy M C).det = (B*M*Bᵀ).det / M.det := by
  intro B C
  let P := fromCols (1 : Matrix I I ℝ) (0 : Matrix I J ℝ)
  let Q := fromCols (0 : Matrix J I ℝ) (1 : Matrix J J ℝ)
  let Z := fromCols Bᵀ (M⁻¹*C)
  have W : fromRows P Cᵀ=fromBlocks (1 : Matrix I I ℝ) (0 : Matrix I J ℝ) Fᵀ (1 : Matrix J J ℝ) := by
    ext i j
    cases i <;> cases j <;> simp [P,C,fromRows,fromCols,fromBlocks,one_apply,eq_comm]
  have V : fromRows B Q=fromBlocks A G 0 1 := by
    ext i j
    cases i <;> cases j <;> rfl
  have p : P*Bᵀ=Aᵀ := by
    rw [show Bᵀ=fromRows Aᵀ Gᵀ by ext i j; cases i <;> rfl]
    simp [P,fromCols_mul_fromRows]
  have q : Q*C=1 := by simp [Q,C,fromCols_mul_fromRows]
  have H : Cᵀ*Bᵀ=0 := by rw [←transpose_mul,show B*C=0 from hc,transpose_zero]
  have z : Z.det=A.det*(energy M C).det := by
    have h := congrArg Matrix.det (stack P Cᵀ Bᵀ (M⁻¹*C))
    rw [W,det_mul,det_fromBlocks_zero₁₂,det_one,det_one,one_mul,one_mul,p,H,
      det_fromBlocks_zero₂₁,det_transpose,←Matrix.mul_assoc Cᵀ] at h
    exact h
  have h := congrArg Matrix.det (show fromRows B Q*M*Z =
      fromBlocks (B*M*Bᵀ) 0 (Q*M*Bᵀ) 1 by
    rw [fromRows_mul,show Z=fromCols Bᵀ (M⁻¹*C) from rfl,stack]
    simp only [Matrix.mul_assoc,←Matrix.mul_assoc M M⁻¹,mul_nonsing_inv M hm,
      Matrix.one_mul,show B*C=0 from hc,q])
  rw [V,det_mul,det_mul,det_fromBlocks_zero₂₁,det_one,mul_one,z,det_fromBlocks_zero₁₂,
    det_one,mul_one] at h
  apply (eq_div_iff hm.ne_zero).mpr
  rw [←h]
  linear_combination -M.det*(energy M C).det * ha

end UV.Circulation
