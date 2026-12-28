import UV.ContinueTwoBandDeterminantSeries
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Vacuum source at finitely many marked times. The strictly retarded Volterra matrix has identity determinant after any instantaneous insertion. Eliminating the interior gives exactly the mixed-boundary Green determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

open Matrix
abbrev Sq (J : Type) := Matrix J J ℂ

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def Retarded (t : I → ℝ) (L : Sq I) := ∀ i j, t i ≤ t j → L i j = 0

def LocalTime (t : I → ℝ) (V : Sq I) := ∀ i j,t i ≠ t j → V i j = 0

omit [DecidableEq I] in
theorem Retarded.mul {t : I → ℝ} {L V : Sq I}
    (hl : Retarded t L) (hv : LocalTime t V) : Retarded t (L*V) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases he : t k = t j
  · rw [hl i k (by rw [he]; exact h),zero_mul]
  rw [hv k j he,mul_zero]

theorem Retarded.det {t : I → ℝ} {L : Sq I} (hl : Retarded t L) :
    (1+L).det=1 := by
  let b := fun i => -t i
  have h : (1+L).BlockTriangular b := by
    intro i j hij
    have hlt : t i < t j := neg_lt_neg_iff.mp hij
    rw [Matrix.add_apply,Matrix.one_apply_ne (ne_of_apply_ne t hlt.ne),
      hl _ _ hlt.le,add_zero]
  rw [h.det]
  apply Finset.prod_eq_one
  intro a _
  have hb : (1+L).toSquareBlock b a = 1 := by
    ext i j
    have hi : -t i.val = a := i.property
    have hj : -t j.val = a := j.property
    change (1+L) i.val j.val = _
    rw [Matrix.add_apply,hl i.val j.val (by linarith),add_zero]
    simp [Matrix.one_apply,Subtype.ext_iff]
  rw [hb,Matrix.det_one]

def returnMap (L V : Sq I) (U : Matrix I J ℂ) := (1+L*V)⁻¹ * U

def boundaryMatrix (C : Sq J) (L V : Sq I) (U : Matrix I J ℂ) (F : Matrix J I ℂ) :=
  C - F*V*returnMap L V U

omit [Fintype J] [DecidableEq J] in
theorem pulse_equation {t : I → ℝ} {L V : Sq I} (hl : Retarded t L)
    (hv : LocalTime t V) (U : Matrix I J ℂ) :
    returnMap L V U = U-L*V*returnMap L V U := by
  have hi : IsUnit (1+L*V).det := by rw [(hl.mul hv).det]; exact isUnit_one
  have h : (1+L*V)*returnMap L V U = U := by
    rw [returnMap,←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hi,Matrix.one_mul]
  rw [Matrix.add_mul,Matrix.one_mul] at h
  exact eq_sub_of_add_eq h

theorem pulse_determinant {t : I → ℝ} {L V : Sq I} (hl : Retarded t L)
    (hv : LocalTime t V) (U : Matrix I J ℂ) (B : Matrix J I ℂ) (C : Sq J) :
    (boundaryMatrix C L V U (C*B)).det = C.det * (1+(L-U*B)*V).det := by
  let P := 1+L*V
  have hd : P.det=1 := (hl.mul hv).det
  have hi : IsUnit P.det := by rw [hd]; exact isUnit_one
  have he : boundaryMatrix C L V U (C*B) = C * (1-(B*V*P⁻¹)*U) := by
    rw [boundaryMatrix,returnMap,Matrix.mul_sub,Matrix.mul_one]
    simp only [P,Matrix.mul_assoc]
  rw [he,Matrix.det_mul,Matrix.det_one_sub_mul_comm]
  have hf : (1-U*(B*V*P⁻¹))*P = 1+(L-U*B)*V := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hi,Matrix.mul_one,Matrix.sub_mul,←Matrix.mul_assoc,
      ←add_sub_assoc]
  rw [←hf,Matrix.det_mul,hd,mul_one]

end UV.FixedShell
