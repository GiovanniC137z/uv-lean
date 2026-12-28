import UV.ContinueCompressedModesDeterminant
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.MeanValue

/-! The real part of the normalized pencil of a skew kernel is exactly the free square norm. We also need the perturbed coercivity constant one half. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

abbrev Mat (I : Type) := Matrix I I ℂ
variable {I : Type} [Fintype I]

def norm2 (x : I → ℂ) := ∑ i,‖x i‖^2

def form (A : Mat I) (x : I → ℂ) := ∑ i, (conj (x i) * (A *ᵥ x) i).re

def Skew (A : Mat I) := ∀ i j,conj (A j i) = -A i j

def Firm (A : Mat I) := ∀ x,norm2 x ≤ 2*form A x

theorem norm2_nonneg (x : I → ℂ) : 0≤norm2 x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem form_add (A B : Mat I) (x : I → ℂ) : form (A+B) x=form A x+form B x := by
  simp [form,add_mulVec,mul_add,Finset.sum_add_distrib]

theorem form_smul (A : Mat I) (t : ℝ) (x : I → ℂ) :
    form ((t:ℂ) • A) x=t*form A x := by
  simp only [form,smul_mulVec,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm,Complex.re_ofReal_mul]

theorem form_expansion (A : Mat I) (x : I → ℂ) :
    form A x=∑ i,∑ j,(conj (x i)* (A i j * x j)).re := by
  simp only [form,mulVec,dotProduct,Finset.mul_sum,Complex.re_sum]

theorem form_skew {A : Mat I} (h : Skew A) (x : I → ℂ) : form A x=0 := by
  have he : form A x= -form A x := by
    rw [form_expansion,form_expansion,Finset.sum_comm,←Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [←Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [←Complex.conj_re (conj (x j)*_),map_mul,map_mul,h,starRingEnd_self_apply]
    simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.neg_re,Complex.neg_im]
    ring
  linarith

variable [DecidableEq I]

theorem form_one (x : I → ℂ) : form 1 x=norm2 x := by
  simp only [form,one_mulVec,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re,norm2]

theorem skew_pencil {A : Mat I} (h : Skew A) (t : ℝ) (x : I → ℂ) :
    form (compressedPencil A t) x=norm2 x := by
  rw [compressedPencil,form_add,form_one,form_smul,form_skew h,mul_zero,add_zero]

theorem pencil_firm {A : Mat I} (h : Skew A) (t : ℝ) :
    Firm (compressedPencil A t) := by
  intro x
  rw [skew_pencil h]
  linarith [norm2_nonneg x]

theorem firm_unit {A : Mat I} (h : Firm A) : IsUnit A := by
  rw [←mulVec_injective_iff_isUnit]
  intro x y hxy
  have ha := h (x-y)
  simp only [form,mulVec_sub,hxy,sub_self,Pi.zero_apply,mul_zero,Complex.zero_re,
    Finset.sum_const_zero] at ha
  funext i
  apply sub_eq_zero.mp
  have hh : ‖(x-y) i‖^2 ≤ norm2 (x-y) :=
    Finset.single_le_sum (f:=fun j => ‖(x-y) j‖^2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hn := norm_nonneg ((x-y) i)
  exact norm_eq_zero.mp (by change ‖(x-y) i‖=0; nlinarith)

end UV.SlabPhoton.FiniteHop

end

/-! The actual determinant derivative along the radial coupling. Factoring at the current matrix avoids choosing a complex logarithm across a cut. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

open Polynomial
open scoped Polynomial Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I]
def radial (A : Mat I) (t : ℝ) := Real.log ‖(compressedPencil A t).det‖

def inverseAt (A : Mat I) (t : ℝ) := Ring.inverse (compressedPencil A t)

theorem origin (A : Mat I) : HasDerivAt (radial A) (A.trace.re) 0 := by
  let P := (1+(X : ℂ[X]) • A.map C).det
  have hp : ∀ z, P.eval z = (1+z • A).det := by
    intro z
    simp [P,eval_det,←smul_eq_mul_diagonal]
  have hd := P.hasDerivAt (0:ℂ)
  rw [show P.derivative.eval 0 = _ from Matrix.derivative_det_one_add_X_smul A] at hd
  have hf : HasDerivAt (fun z : ℂ => (1+z • A).det) A.trace 0 := by
    simpa only [←hp] using hd
  have hz := hf.clog (by simp)
  simpa [Complex.log_re,radial,compressedPencil] using hz.real_of_complex

theorem radial_deriv {A : Mat I} (h : Skew A) (t : ℝ) :
    HasDerivAt (radial A) (inverseAt A t*A).trace.re t := by
  let U := compressedPencil A t
  let B := inverseAt A t*A
  have hu : IsUnit U := firm_unit (pencil_firm h t)
  have hmul : U*B=A := by
    change U*(Ring.inverse U*A) = _
    rw [←mul_assoc,Ring.mul_inverse_cancel U hu,one_mul]
  have he (s : ℝ) : compressedPencil A s=U*compressedPencil B (s-t) := by
    rw [compressedPencil B,mul_add,mul_one,Matrix.mul_smul,hmul,Complex.ofReal_sub,sub_smul]
    unfold U compressedPencil
    abel
  have hx : U.det≠0 := isUnit_iff_ne_zero.mp (isUnit_iff_isUnit_det U |>.mp hu)
  have hn (s : ℝ) : (compressedPencil B (s-t)).det ≠ 0 := by
    have hi := firm_unit (pencil_firm h s)
    rw [he,isUnit_iff_isUnit_det,det_mul,isUnit_mul_iff] at hi
    exact isUnit_iff_ne_zero.mp hi.2
  have heq : radial A = fun s => Real.log ‖U.det‖ + radial B (s-t) := by
    funext s
    rw [radial,he,det_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hx)
      (norm_ne_zero_iff.mpr (hn _))]
    rfl
  rw [heq]
  have hd : HasDerivAt (radial B) B.trace.re (t-t) := by simpa using origin B
  exact (hd.comp_sub_const _ _).const_add _

end UV.SlabPhoton.FiniteHop

end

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

end

/-! A scalar kernel on positive cubature weights. Distance is allowed to vanish between different spin states or congruent points. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type}

structure Mesh (I : Type) where
  r : I → ℝ
  d : I → I → ℝ
  r0 : ∀ i,0≤r i
  d0 : ∀ i j,0≤d i j
  diag : ∀ i,d i i=0
  symm : ∀ i j,d i j=d j i
  triangle : ∀ i j k,d i k≤d i j+d j k

variable (M : Mesh I)

def decay (s : ℝ) (i j : I) := Real.exp (-s*M.d i j)
def shell (s : ℝ) : Matrix I I ℝ := Matrix.of fun i j => M.r i*M.r j*decay M s i j
def Row [Fintype I] (s K : ℝ) := ∀ i, (∑ j, M.r j^2*decay M s i j)≤K

theorem decay_pos (s : ℝ) (i j : I) : 0<decay M s i j := Real.exp_pos _
theorem decay_symm (s : ℝ) (i j : I) : decay M s j i=decay M s i j := by rw [decay,decay,M.symm j i]

theorem decay_anti {s t : ℝ} (hst : s≤t) (i j : I) : decay M t i j≤decay M s i j :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hst) (M.d0 _ _))

theorem shell_eq (s : ℝ) (i j : I) : shell M s i j=M.r i*M.r j*decay M s i j := rfl
theorem shell_pos (s : ℝ) (i j : I) : 0≤shell M s i j :=
  mul_nonneg (mul_nonneg (M.r0 i) (M.r0 j)) (decay_pos M s i j).le
theorem shell_symm (s : ℝ) (i j : I) : shell M s j i=shell M s i j := by
  rw [shell_eq,shell_eq,decay_symm M s i j,mul_comm (M.r j)]
theorem shell_anti {s t : ℝ} (hst : s≤t) (i j : I) : shell M t i j≤shell M s i j :=
  mul_le_mul_of_nonneg_left (decay_anti M hst i j) (mul_nonneg (M.r0 i) (M.r0 j))

variable [Fintype I]
theorem row_weaken {s t K : ℝ} (hs : Row M s K) (hst : s≤t) : Row M t K :=
  fun i => (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (decay_anti M hst i j) (sq_nonneg _)).trans (hs i)

theorem shell_squared {s K : ℝ} (hs : Row M (s+s) K) (i : I) :
    (∑ j,shell M s i j ^ 2)≤M.r i^2*K := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (hs i) (sq_nonneg _))
  rw [Finset.mul_sum]
  apply le_of_eq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shell_eq,mul_pow,mul_pow,mul_assoc,decay,decay,sq (Real.exp _),←Real.exp_add]
  rw [show -s*M.d i j + -s*M.d i j = -(s+s)*M.d i j by ring]

end UV.SlabPhoton.FiniteHop

end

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
  have H : 2*(∑ i,∑ j, ‖x i‖*shell M s i j*‖x j‖)≤∑ i,∑ j,F i j+F j i := by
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

end

