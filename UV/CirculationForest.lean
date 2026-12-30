import UV.CirculationMinor

/-! Number the tree edges first. The selected incidence minor has squared
determinant one by the graph theorem. No determinant hypothesis is needed. -/
noncomputable section
open Matrix
open scoped Matrix
namespace UV.Circulation
variable {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

theorem tree_minor (s t : Fin n → Option (Fin n)) (tree : (groundedSupportGraph s t).IsTree) :
    ((groundedNetworkIncidence s t)ᵀ).det^2=1 := by
  have h := (grounded_incidence_injective_iff_tree s t (by simp)).mpr tree
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp h)
  exact (grounded_incidence_det_sq s t).resolve_left
    (by rw [det_transpose]; exact pow_ne_zero _ hu.ne_zero)

theorem fundamental (s t : Fin n → Option (Fin n)) (tree : (groundedSupportGraph s t).IsTree)
    (G : Matrix (Fin n) J ℝ) (M : Matrix (Fin n ⊕ J) (Fin n ⊕ J) ℝ) (hm : IsUnit M.det) :
    let A := (groundedNetworkIncidence s t)ᵀ
    let B := fromCols A G
    let C := fromRows (-(A⁻¹*G)) (1 : Matrix J J ℝ)
    B*C=0 ∧ (∀ F : Matrix (Fin n) J ℝ, B*fromRows F (1 : Matrix J J ℝ)=0 → F= -(A⁻¹*G)) ∧
      (energy M C).det=(B*M*Bᵀ).det/M.det := by
  intro A B C
  have ha : A.det^2=1 := tree_minor s t tree
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr fun h => by simp [h] at ha
  have hc : B*C=0 := by
    rw [show B=fromCols A G from rfl,show C=fromRows (-(A⁻¹*G)) (1 : Matrix J J ℝ) from rfl,
      fromCols_mul_fromRows,Matrix.mul_neg,←Matrix.mul_assoc,mul_nonsing_inv _ hu]
    simp
  refine ⟨hc,?_,minor A G _ ha M hm hc⟩
  intro F h
  rw [show B=fromCols A G from rfl,fromCols_mul_fromRows,Matrix.mul_one,add_eq_zero_iff_eq_neg] at h
  rw [←Matrix.mul_neg,←h,←Matrix.mul_assoc,nonsing_inv_mul _ hu,Matrix.one_mul]

end UV.Circulation
