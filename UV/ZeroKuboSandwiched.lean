import UV.ZeroKuboAccretive

/-! A two-sided estimate on the integral part of the inverse. The two exterior rows supply the quadrature weights, even when a weight vanishes. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I]

theorem dot_bound (x y : I → ℂ) : ‖x ⬝ᵥ y‖^2 ≤ norm2 x*norm2 y := by
  unfold dotProduct
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
  simp only [norm_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem firm_bound {A : Mat I} (h : Firm A) (x : I → ℂ) :
    norm2 x ≤ 4*norm2 (A *ᵥ x) := by
  have hf : form A x ≤ ‖(fun i => conj (x i)) ⬝ᵥ (A *ᵥ x)‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [dotProduct,Complex.re_sum]
    exact le_rfl
  have h1 : (norm2 x)^2 ≤ (2*‖(fun i => conj (x i)) ⬝ᵥ (A *ᵥ x)‖)^2 :=
    pow_le_pow_left₀ (norm2_nonneg _) ((h x).trans
      (mul_le_mul_of_nonneg_left hf (by norm_num))) 2
  have h2 := dot_bound (fun i => conj (x i)) (A *ᵥ x)
  have he : norm2 (fun i => conj (x i))=norm2 x := by simp [norm2]
  rw [he] at h2
  rcases (norm2_nonneg x).eq_or_lt with hz|hp
  · rw [←hz]; exact mul_nonneg (by norm_num) (norm2_nonneg _)
  apply le_of_mul_le_mul_left _ hp
  nlinarith

variable [DecidableEq I]
theorem middle {A B : Mat I} (h : Firm A) (he : A*B=1) (L R : Mat I) (i j : I) :
    ‖(L*(B*R)) i j‖^2 ≤ 4*norm2 (L i)*norm2 (fun k => R k j) := by
  let v := fun k => R k j
  have hb := firm_bound h (B *ᵥ v)
  rw [mulVec_mulVec,he,one_mulVec] at hb
  have hh := dot_bound (L i) (B *ᵥ v)
  change ‖(L i) ⬝ᵥ (B *ᵥ v)‖^2 ≤ 4*norm2 (L i)*norm2 v
  apply hh.trans
  rw [mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (norm2_nonneg _)

theorem split_inverse {A B : Mat I} (he : (1+A)*B=1) (he' : B*(1+A)=1) :
    B-1 = -A+A*(B*A) := by
  rw [add_mul,one_mul] at he
  rw [mul_add,mul_one] at he'
  rw [show B*A=1-B from eq_sub_of_add_eq' he',mul_sub,mul_one]
  rw [show A*B=1-B from eq_sub_of_add_eq' he]
  abel

end UV.SlabPhoton.FiniteHop
