import UV.ZeroKuboMesh

/-! The scalar Schur estimate acts directly on the real quadratic form. No division by a point mass is used. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] (M : Mesh I)
    {s K c : ℝ} (hs : Row M s K)

omit [Fintype I] in
theorem two_product (i j : I) (x : I → ℂ) (s : ℝ) :
    2*(‖x i‖*shell M s i j*‖x j‖) ≤
      ‖x i‖^2*(M.r j^2*decay M s i j) + ‖x j‖^2*(M.r i^2*decay M s j i) := by
  rw [shell_eq,decay_symm M s i j]
  nlinarith only [mul_nonneg (sq_nonneg (‖x i‖*M.r j-‖x j‖*M.r i))
    (decay_pos M s i j).le]

include hs
theorem schur (x : I → ℂ) :
    (∑ i,∑ j, ‖x i‖*shell M s i j*‖x j‖) ≤ K*norm2 x := by
  let F (i j : I) := ‖x i‖^2*(M.r j^2*decay M s i j)
  have hf : (∑ i,∑ j,F i j) ≤ K*norm2 x := by
    unfold norm2
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold F
    rw [←Finset.mul_sum,mul_comm K]
    exact mul_le_mul_of_nonneg_left (hs i) (sq_nonneg _)
  have H : 2*(∑ i,∑ j, ‖x i‖*shell M s i j*‖x j‖)≤∑ i,∑ j,(F i j+F j i) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => two_product M i j x s
  simp only [Finset.sum_add_distrib] at H
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun i j => F j i)] at H
  linarith

theorem form_bound (hc : 0≤c) {B : Mat I} (hb : ∀ i j,‖B i j‖≤c*shell M s i j)
    (x : I → ℂ) : |form B x| ≤ c*K*norm2 x := by
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (schur M hs x) hc)
  rw [form_expansion]
  simp only [Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_)
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_mul,Complex.norm_conj]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hb i j) (norm_nonneg _)) (norm_nonneg _)).trans_eq
      (by ring)

variable [DecidableEq I]
theorem perturb (h0 : 0≤c) {A B : Mat I} (ha : Skew A)
    (hb : ∀ i j,‖(B-A) i j‖ ≤ c*shell M s i j)
    (hc : c*K≤1/2) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    Firm (compressedPencil B t) := by
  intro x
  have he : compressedPencil B t=compressedPencil A t+(t:ℂ) • (B-A) := by
    simp only [compressedPencil,smul_sub]
    abel
  have hp := (form_bound M hs h0 hb x).trans (mul_le_mul_of_nonneg_right hc (norm2_nonneg _))
  rw [he,form_add,skew_pencil ha,form_smul]
  have hh : - (1/2*norm2 x) ≤ t*form (B-A) x := by
    rw [←neg_le_neg_iff,←mul_neg]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs _) ht.1).trans
      ((mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hp) |>.trans_eq (neg_neg _).symm
  linarith

end UV.SlabPhoton.FiniteHop
