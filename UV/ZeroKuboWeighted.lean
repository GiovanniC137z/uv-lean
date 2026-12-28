import UV.ZeroKuboBudget

/-! Weighted row estimates for nonnegative comparison kernels. Submultiplicativity keeps the same distance exponent through an arbitrary finite product. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] (M : Mesh I) (a : ℝ)
def reach (i j : I) := Real.exp (a*M.d i j)*M.r j

structure Paid (P : Table I) (C : ℝ) : Prop where
  pos : 0≤C
  nn : ∀ i j,0≤P i j
  pay : ∀ i,(∑ j,P i j*reach M a i j)≤C*M.r i

variable {M a} {P Q : Table I} {b c : ℝ}
theorem Paid.add (hp : Paid M a P b) (hq : Paid M a Q c) : Paid M a (P+Q) (b+c) where
  pos := add_nonneg hp.pos hq.pos
  nn i j := add_nonneg (hp.nn i j) (hq.nn i j)
  pay i := by
    simp only [Matrix.add_apply,add_mul,Finset.sum_add_distrib]
    exact add_le_add (hp.pay i) (hq.pay i)

theorem Paid.scale (hp : Paid M a P b) (hc : 0≤c) : Paid M a (c • P) (c*b) where
  pos := mul_nonneg hc hp.pos
  nn i j := mul_nonneg hc (hp.nn i j)
  pay i := by
    simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hp.pay i) hc

theorem Paid.mul (hp : Paid M a P b) (hq : Paid M a Q c) (ha : 0≤a) : Paid M a (P*Q) (b*c) where
  pos := mul_nonneg hp.pos hq.pos
  nn i j := Finset.sum_nonneg fun k _ => mul_nonneg (hp.nn i k) (hq.nn k j)
  pay i := by
    have h (k j : I) : reach M a i j ≤ Real.exp (a*M.d i k)*reach M a k j := by
      rw [reach,reach,←mul_assoc,←Real.exp_add,←mul_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (M.triangle i k j) ha)) (M.r0 j)
    simp only [Matrix.mul_apply,Finset.sum_mul]
    rw [Finset.sum_comm,mul_comm b c,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hp.pay i) hq.pos)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    calc
      _ ≤ ∑ j,P i k*Real.exp (a*M.d i k)*(Q k j*reach M a k j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        apply (mul_le_mul_of_nonneg_left (h k j)
          (mul_nonneg (hp.nn i k) (hq.nn k j))).trans_eq
        ring
      _ ≤ _ := by
        rw [←Finset.mul_sum]
        apply (mul_le_mul_of_nonneg_left (hq.pay k)
          (mul_nonneg (hp.nn i k) (Real.exp_pos _).le)).trans_eq
        unfold reach
        ring

theorem paid_one [DecidableEq I] (M : Mesh I) (a : ℝ) : Paid M a 1 1 where
  pos := zero_le_one
  nn i j := by simp [one_apply]; split <;> norm_num
  pay i := by simp [one_apply,reach,M.diag]

theorem paid_shell {s : ℝ} (hc : 0≤c) (h : Row M (s-a) c) :
    Paid M a (shell M s) c where
  pos := hc
  nn := shell_pos M s
  pay i := by
    rw [mul_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left (h i) (M.r0 i))
    rw [Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
    have hh : decay M s i j*Real.exp (a*M.d i j)=decay M (s-a) i j := by
      rw [decay,decay,←Real.exp_add]
      congr 1
      ring
    rw [shell_eq,reach,←hh]
    ring

end UV.SlabPhoton.FiniteHop
