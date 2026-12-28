import UV.ZeroKuboExponential

/-! An entrywise bound on the non-identity piece of the inverse. The estimate is uniform on the entire radial interval. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] (M : Mesh I) {K B s : ℝ}
    (hK : 0≤K) (hr : Row M 1 K) (hB : 0≤B)
    (hs : 0≤s) (hu : s≤1) (hc : s*B*K≤1/2)

def reserve (B K : ℝ) := B+2*B^2*K
theorem reserve_pos (hB : 0≤B) (hK : 0≤K) : 0≤reserve B K := by unfold reserve;positivity

include hr
theorem row_square {v : I → ℂ} {i : I} (h : ∀ j, ‖v j‖≤B*shell M 1 i j) :
    norm2 v ≤ B^2*(M.r i^2*K) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (shell_squared M (row_weaken M hr (show (1:ℝ)≤1+1 by norm_num)) i) (sq_nonneg B))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (pow_le_pow_left₀ (norm_nonneg _) (h j) 2).trans_eq (mul_pow ..)

variable [DecidableEq I]
include hK

theorem middle_bound {A G : Mat I} (hh : Firm (1+A)) (hg : (1+A)*G=1)
    (hi : G*(1+A)=1) (h : ∀ i j, ‖A i j‖≤B*shell M 1 i j) (i j : I) :
    ‖(G-1) i j‖≤reserve B K * (M.r i*M.r j) := by
  have hi' := row_square M hr hB (h i)
  have hj' := row_square M hr hB (i:=j) (v:=fun u => A u j) (fun u =>
    (h u j).trans_eq (by rw [shell_symm M 1 j u]))
  have ha : ‖(A*(G*A)) i j‖ ≤ 2*B^2*K*(M.r i*M.r j) := by
    apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (mul_nonneg (M.r0 i) (M.r0 j)))
    apply (middle hh hg A A i j).trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hi' (by norm_num)) hj'
      (norm2_nonneg _) (by positivity)).trans_eq
    ring
  have hb : ‖A i j‖≤B*(M.r i*M.r j) := by
    apply (h i j).trans
    apply mul_le_mul_of_nonneg_left _ hB
    rw [shell_eq]
    exact mul_le_of_le_one_right (mul_nonneg (M.r0 i) (M.r0 j))
      (Real.exp_le_one_iff.mpr (by nlinarith [M.d0 i j]))
  rw [split_inverse hg hi,Matrix.add_apply,Matrix.neg_apply,reserve,add_mul]
  exact (norm_add_le ..).trans (add_le_add (by rwa [norm_neg]) ha)

include hs hu hc hB
theorem inverse_bound {A : Mat I} (ha : ∀ i j, ‖A i j‖≤B*shell M 3 i j)
    (h : Skew A) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (i j : I) :
    ‖(inverseAt A t -1) i j‖ ≤ reserve B K * shell M s i j := by
  let p := weight M s j
  let T := twist p A
  let U := (t:ℂ) • T
  let G := inverseAt T t
  have hf : Firm (1+U) := perturb M hr (mul_nonneg hs hB) h
    (conjugate_cost M hs hu hB ha j) hc ht
  have hg : (1+U)*G=1 := Ring.mul_inverse_cancel _ (firm_unit hf)
  have hi : G*(1+U)=1 := Ring.inverse_mul_cancel _ (firm_unit hf)
  have hb (k l : I) : ‖U k l‖≤B*shell M 1 k l := by
    rw [show U=(t:ℂ) • T from rfl,Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (conjugate_row M hs hu hB ha j k l)
  have hh : ‖twist p (inverseAt A t-1) i j‖ ≤ reserve B K * (M.r i*M.r j) := by
    rw [twist_sub,twist_one,twist_inverse p h t hf]
    exact middle_bound M hK hr hB hf hg hi hb i j
  rw [twist_norm] at hh
  simp only [p,weight,Complex.ofReal_re,M.diag,mul_zero,sub_zero] at hh
  rw [shell_eq,decay,neg_mul,Real.exp_neg,←mul_assoc,mul_inv_eq_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact hh

end UV.SlabPhoton.FiniteHop
