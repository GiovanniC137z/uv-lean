import Mathlib.Analysis.InnerProductSpace.Positive

/-! Product-packet calibration for a finite Schmidt expansion. Positivity
of the loss controls its cross terms even between different products. -/
noncomputable section
open Finset
open scoped ComplexInnerProductSpace
namespace UV.Recoil

theorem schmidt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (E : H →ₗ[ℂ] H) (pos : (1-E).IsPositive)
    (v : Fin n → H) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (norm : ∑ i, c i^2 = 1) (ψ : H) (unit : ‖ψ‖ = 1)
    (expansion : ψ = ∑ i, (c i : ℂ) • v i)
    {ε : ℝ} (he : 0 ≤ ε) (loss : ∀ i, (⟪v i,(1-E) (v i)⟫).re ≤ ε) :
    1-(⟪ψ,E ψ⟫).re ≤ ε*(∑ i, c i)^2 ∧ ε*(∑ i, c i)^2 ≤ ε*n := by
  let A : H →ₗ[ℂ] H := 1-E
  have cross (i j) : (⟪v i,A (v j)⟫).re ≤ ε := by
    have hp : 0 ≤ (⟪v i-v j,A (v i-v j)⟫).re := pos.re_inner_nonneg_right _
    rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right] at hp
    simp only [Complex.sub_re] at hp
    have hij : (⟪v j,A (v i)⟫).re = (⟪A (v i),v j⟫).re := inner_re_symm (𝕜:=ℂ) _ _
    rw [show ⟪A (v i),v j⟫ = ⟪v i,A (v j)⟫ from pos.isSymmetric _ _] at hij
    change ∀ k, (⟪v k,A (v k)⟫).re ≤ ε at loss
    linarith [loss i,loss j]
  constructor
  · have eq : 1-(⟪ψ,E ψ⟫).re = (⟪ψ,A ψ⟫).re := by
      have h : (⟪ψ,ψ⟫).re = 1 := by simpa [unit] using (norm_sq_eq_re_inner (𝕜:=ℂ) ψ).symm
      simp [A,inner_sub_right,h]
    rw [eq,expansion,map_sum,sum_inner,pow_two,Finset.sum_mul,Finset.mul_sum]
    simp only [inner_sum,Complex.re_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [map_smul,inner_smul_left,inner_smul_right]
    simp only [Complex.conj_ofReal,Complex.re_ofReal_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cross i j) (hc j))
      (hc i)).trans_eq (by ring)
  · have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) c (fun _ => (1:ℝ))
    exact mul_le_mul_of_nonneg_left (by simpa [norm] using h) he

end UV.Recoil
