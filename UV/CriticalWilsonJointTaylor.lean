import UV.WilsonChargeTaylorBound

/-! A radius inversely proportional to both the base size and the marked norms makes the complex perturbation small in the relative determinant estimate. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson.Simultaneous

set_option maxHeartbeats 1500000


open UV.WilsonCharge Finset
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E}
    {D : ℕ → ℝ} {x A : ℝ} {z : ℂ}

theorem marks_one (n : ℕ) (hd : ∀ k, 0 ≤ D k) : 1 ≤ markScale D n :=
  le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => hd _))

theorem radius_control (n : ℕ) (hA : 0 ≤ A) (bd : ∀ k, ‖iteratedDeriv k f x‖ ≤ D k)
    (hz : ‖z‖ = ((1+A)*markScale D n)⁻¹) :
    (1+A)*‖sourceTaylor f x n z - f x‖ ≤ 1 := by
  have hd : ∀ k, 0 ≤ D k := fun k => (norm_nonneg _).trans (bd k)
  have hm := marks_one n hd
  have hu : 1 ≤ (1+A)*markScale D n := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right hA) hm
  have small := hz.trans_le (inv_le_one_of_one_le₀ hu)
  have each (k : ℕ) :
      ‖((((k+1).factorial:ℂ)⁻¹)*z^(k+1)) • iteratedDeriv (k+1) f x‖
        ≤ ‖z‖ * D (k+1) := by
    rw [norm_smul,norm_mul,norm_inv,norm_pow,Complex.norm_natCast,pow_succ]
    refine mul_le_mul ?_ (bd _) (norm_nonneg _) (norm_nonneg _)
    apply (mul_le_of_le_one_left (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (k+1)))).trans
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) small)
  have hp : ‖sourceTaylor f x n z - f x‖ ≤ ‖z‖ * markScale D n := by
    rw [sourceTaylor,sum_range_succ']
    simp only [Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,mul_one,one_smul,
      iteratedDeriv_zero,add_sub_cancel_right]
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (fun k _ => each k)).trans
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_
  rw [hz,mul_left_comm,inv_mul_cancel₀ (zero_lt_one.trans_le hu).ne']

end UV.CriticalWilson.Simultaneous
