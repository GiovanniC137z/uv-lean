import UV.EditionProbe
import UV.EditionBalance
import UV.MeasuredFinishCharged

/-! The measured polar observable in the Hermitian charged form.
In arbitrary finite dimension the sign from the negative Euclidean
quadratic term cancels between the two Gaussian integrals. -/
noncomputable section
namespace UV.EditionPolar
open Matrix DiracArrow

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def integral (D P : Matrix ι ι ℂ) {n : ℕ} (L : Matrix (Fin n) ι ℂ)
    (R : Matrix ι (Fin n) ℂ) :=
  SectorPlane.orderedBerezinIntegral (Fintype.card (ι ⊕ Fin n))
    (ownerReindex (Fintype.equivFin (ι ⊕ Fin n)).symm
      (IsNilpotent.exp (-euclideanSourceAction ι (Fin n)
        (quadraticAction ι D) (P * R) (L * P))))

theorem vacuum (D P : Matrix ι ι ℂ) :
    integral D P (n:=0) 0 0 = (-1:ℂ)^Fintype.card ι * D.det := by
  rw [integral,euclidean_source_action_eq_quadratic,←quadratic_action_neg,
    berezin_reindexed_exp_quadratic,ChargedDirichlet.finite_berezin_eq_det,det_neg]
  simp [det_fromBlocks_zero₂₁]

theorem readout (D P : Matrix ι ι ℂ) (hu : IsUnit D) {n : ℕ}
    (L : Matrix (Fin n) ι ℂ) (R : Matrix ι (Fin n) ℂ) :
    integral D P L R = (-1:ℂ)^Fintype.card ι * D.det *
      SectorPlane.orderedBerezinIntegral n
        (IsNilpotent.exp (quadraticAction (Fin n) (L * (P * D⁻¹ * P) * R))) := by
  letI := hu.invertible
  rw [integral,euclidean_source_action_eq_quadratic,←quadratic_action_neg,
    berezin_reindexed_exp_quadratic,ChargedDirichlet.finite_berezin_eq_det,det_neg,
    det_fromBlocks₁₁,invOf_eq_nonsing_inv,ordered_berezin_exp_quadratic,
    Fintype.card_sum, pow_add]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, zero_sub, Matrix.mul_assoc, det_neg]
  rw [Fintype.card_fin]
  have sq : (-1:ℂ)^n * (-1:ℂ)^n = 1 := by rw [←mul_pow]; simp
  linear_combination ((-1:ℂ)^Fintype.card ι * D.det * (L * (P * (D⁻¹ * (P * R)))).det) * sq

/-- Every paired coefficient, including the empty list. The same
square root P acts on both legs. M = P². The Maxwell action stays
outside the charged integration. -/
theorem measured (G M P G₀ M₀ P₀ : Matrix ι ι ℂ)
    (h : IsUnit (G*M)) (h₀ : IsUnit (G₀*M₀)) (hs : P*P=M)
    (hc : G*P = P*G) (S : ℝ) {n : ℕ}
    (L : Matrix (Fin n) ι ℂ) (R : Matrix ι (Fin n) ℂ) :
    let K := P * (G*M)⁻¹ * P
    integral (G₀*M₀) P₀ (n:=0) 0 0 ≠ 0 ∧ K = G⁻¹ ∧
    (Real.exp (-S):ℂ) * integral (G*M) P L R /
         integral (G₀*M₀) P₀ (n:=0) 0 0 =
      (Real.exp (-S):ℂ) * ((G*M).det / (G₀*M₀).det) *
        SectorPlane.orderedBerezinIntegral n
          (IsNilpotent.exp (quadraticAction (Fin n) (L * K * R))) := by
  have hp : IsUnit P.det := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp h
    rw [←hs,det_mul,det_mul] at hu
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hu)
  have hne := ((Matrix.isUnit_iff_isUnit_det _).mp h₀).ne_zero
  intro K
  rw [vacuum,readout _ _ h]
  refine ⟨mul_ne_zero (pow_ne_zero _ (by norm_num)) hne,?_,?_⟩
  · unfold K; rw [←hs]; exact MeasuredFinish.conjugate_open G P hp hc
  · unfold K
    have hn := pow_ne_zero (Fintype.card ι) (by norm_num : (-1:ℂ) ≠ 0)
    field_simp

end UV.EditionPolar
