import UV.RevisionBoundarySchur
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! The finite normal regulator of the Maxwell/Dirac parent. The
multipliers and their duals are independent, and the hidden determinant
is independent of the field on the visited layer. -/

noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace UV.ChargedDirichlet

variable {n b l : Type*} [Fintype n] [DecidableEq n] [Fintype l]

def hidden (H B : Matrix n n ℂ) := fromBlocks B Hᴴ H 0

theorem hidden_inverse (H B : Matrix n n ℂ) (h : IsUnit H.det) :
    (hidden H B)⁻¹ = fromBlocks 0 H⁻¹ H⁻¹ᴴ (- (H⁻¹ᴴ * B * H⁻¹)) := by
  have hv := congrArg conjTranspose (nonsing_inv_mul H h)
  simp only [conjTranspose_mul,conjTranspose_one] at hv
  apply inv_eq_right_inv
  simp only [hidden,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
    add_zero,zero_add,hv,mul_nonsing_inv H h,Matrix.mul_neg,←Matrix.mul_assoc,
    Matrix.one_mul,add_neg_cancel,neg_zero,fromBlocks_one]

/-- The finite Berezin normalization retains its dimension sign; its
field dependence vanishes exactly, including at a singular layer matrix B. -/
theorem hidden_determinant (H B : Matrix n n ℂ) (h : IsUnit H.det) :
    (hidden H B).det = (-1:ℂ)^(Fintype.card n) * (Complex.normSq H.det : ℂ) := by
  classical
  have hstar : IsUnit Hᴴ.det := by rw [det_conjTranspose]; exact h.star
  letI : Invertible Hᴴ := (isUnit_iff_isUnit_det Hᴴ |>.mpr hstar).invertible
  let U : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks 1 0 (1-Hᴴ⁻¹*B) 1
  have du : U.det = 1 := by simp [U]
  have step : hidden H B * U = fromBlocks Hᴴ Hᴴ H 0 := by
    simp [hidden,U,fromBlocks_multiply,mul_sub,←Matrix.mul_assoc,mul_nonsing_inv Hᴴ hstar]
  have d := congrArg det step
  rw [det_mul,du,mul_one,det_fromBlocks₁₁,Matrix.mul_assoc,invOf_mul_self] at d
  rw [d,Matrix.mul_one,zero_sub,det_neg,det_conjTranspose,←Complex.mul_conj]
  change (starRingEnd ℂ) H.det * ((-1:ℂ)^_ * H.det) = _
  ring

/-- The Schur complement is the physical boundary operator with one
normal readout on each side of the visited vertex. No inverse of the
boundary operator or the background matrix is required. -/
theorem induced_boundary (H : Matrix n n ℂ) (J : Matrix n b ℂ)
    (C : Matrix l n ℂ) (V : Matrix l l ℂ) (D : Matrix b b ℂ)
    (h : IsUnit H.det) :
    let P := C * H⁻¹ * J
    let B := Cᴴ * V * C
    D - fromCols 0 (-Jᴴ) * (hidden H B)⁻¹ * fromRows 0 (-J) = D + Pᴴ * V * P := by
  intro P B
  rw [hidden_inverse H B h,fromCols_mul_fromBlocks,fromCols_mul_fromRows]
  simp [P,B,conjTranspose_mul,Matrix.mul_assoc]

/-- The full determinant factors even at zeros of the reduced source;
the hidden factor can therefore be removed before the background
integral. -/
theorem parent_determinant [Fintype b] [DecidableEq b] (H : Matrix n n ℂ) (J : Matrix n b ℂ) (C : Matrix l n ℂ)
    (V : Matrix l l ℂ) (D : Matrix b b ℂ) (h : IsUnit H.det) :
    let P := C * H⁻¹ * J
    let B := Cᴴ * V * C
    (fromBlocks D (fromCols 0 (-Jᴴ)) (fromRows 0 (-J)) (hidden H B)).det =
      ((-1:ℂ)^Fintype.card n * (Complex.normSq H.det : ℂ)) * (D+Pᴴ*V*P).det := by
  intro P B
  have hn : (Complex.normSq H.det : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (fun hz => h.ne_zero (Complex.normSq_eq_zero.mp hz))
  have hu : IsUnit (hidden H B).det := by
    rw [hidden_determinant H B h,isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hn
  letI : Invertible (hidden H B) := (isUnit_iff_isUnit_det _ |>.mpr hu).invertible
  rw [det_fromBlocks₂₂,invOf_eq_nonsing_inv,hidden_determinant H B h]
  rw [induced_boundary H J C V D h]

end UV.ChargedDirichlet
