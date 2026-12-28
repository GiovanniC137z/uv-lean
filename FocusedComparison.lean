import UV.ContinueCompressedModesDeterminant
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Average
import UV.HeatLinkChiralKernel
import Mathlib.Topology.MetricSpace.HausdorffDistance
import UV.ExponentialTail
import UV.ZeroHeatLift
import UV.ContinueWilsonSpinNorm
import UV.HeatLinkMaxwellField
import UV.RelativeChordFrame
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.UniformSpace.HeineCantor
import UV.ZeroHeatRestore
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import UV.HeatLinkMaxwellCovariance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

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
    rw [form_expansion]
    conv_lhs => rw [Finset.sum_comm]
    rw [←Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [←Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [←Complex.conj_re (conj (x j)*_),map_mul,map_mul,h i j,starRingEnd_self_apply]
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
    change _ = U*(1+((s-t:ℝ):ℂ) • B)
    rw [mul_add,mul_one,Matrix.mul_smul,hmul,Complex.ofReal_sub,sub_smul]
    unfold U compressedPencil
    abel
  have hx : U.det≠0 := isUnit_iff_ne_zero.mp (isUnit_iff_isUnit_det U |>.mp hu)
  have hn (s : ℝ) : (compressedPencil B (s-t)).det ≠ 0 := by
    have hi := firm_unit (pencil_firm h s)
    rw [he,isUnit_iff_isUnit_det,det_mul,isUnit_iff_ne_zero,mul_ne_zero_iff] at hi
    exact hi.2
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

end

/-! Diagonal similarity for both real exponential weights and the periodic unitary gauge at an arbitrary root. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} (p : I → ℂ)
def twist (A : Mat I) : Mat I := Matrix.of (fun i j => Complex.exp (p i-p j)*A i j)

theorem twist_apply (A : Mat I) (i j : I) :
    twist p A i j=Complex.exp (p i-p j)*A i j := rfl
theorem twist_diag (A : Mat I) (i : I) : twist p A i i=A i i := by simp [twist]
theorem twist_norm (A : Mat I) (i j : I) :
    ‖twist p A i j‖=Real.exp ((p i).re-(p j).re)*‖A i j‖ := by
  rw [twist_apply,norm_mul,Complex.norm_exp,Complex.sub_re]
theorem twist_add (A B : Mat I) : twist p (A+B)=twist p A+twist p B := by
  ext i j; simp [twist,mul_add]
theorem twist_sub (A B : Mat I) : twist p (A-B)=twist p A-twist p B := by
  ext i j; simp [twist,mul_sub]
theorem twist_mul [Fintype I] (A B : Mat I) :
    twist p (A*B) = twist p A*twist p B := by
  ext i j
  simp only [twist_apply,mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_mul_mul_comm,←Complex.exp_add,sub_add_sub_cancel]
theorem twist_one [DecidableEq I] : twist p (1 : Mat I)=1 := by
  ext i j
  by_cases h : i=j
  · subst j; rw [twist_diag]
  simp [twist,one_apply_ne h]

theorem twist_skew {A : Mat I} (h : Skew A) (hp : ∀ i,conj (p i)= -p i) :
    Skew (twist p A) := by
  intro i j
  rw [twist_apply,twist_apply,map_mul,h,←Complex.exp_conj,map_sub,hp,hp,neg_sub_neg,mul_neg]

variable [Fintype I] [DecidableEq I]
omit [Fintype I] in
theorem twist_pencil (A : Mat I) (t : ℝ) :
    twist p (compressedPencil A t)=compressedPencil (twist p A) t := by
  unfold compressedPencil
  rw [twist_add,twist_one]
  congr 1
  ext i j
  simp only [twist_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem left_inverse {A : Mat I} (h : Skew A) (t : ℝ) :
    inverseAt A t*compressedPencil A t=1 :=
  Ring.inverse_mul_cancel _ (firm_unit (pencil_firm h t))

theorem right_inverse {A : Mat I} (h : Skew A) (t : ℝ) :
    compressedPencil A t*inverseAt A t=1 :=
  Ring.mul_inverse_cancel _ (firm_unit (pencil_firm h t))

theorem twist_inverse {A : Mat I} (h : Skew A) (t : ℝ) (ht : Firm (compressedPencil (twist p A) t)) :
    twist p (inverseAt A t)=inverseAt (twist p A) t := by
  have he := congrArg (twist p) (left_inverse h t)
  rw [twist_mul,twist_pencil,twist_one] at he
  change _=Ring.inverse _
  rw [←one_mul (Ring.inverse _),←he,mul_assoc,Ring.mul_inverse_cancel _ (firm_unit ht),mul_one]

theorem root_invariant {A : Mat I} (h : Skew A) (hp : ∀ i,conj (p i)= -p i)
    (t : ℝ) (i : I) :
    (inverseAt (twist p A) t * twist p A) i i=(inverseAt A t*A) i i := by
  rw [←twist_inverse p h t (pencil_firm (twist_skew p h hp) t),←twist_mul,twist_diag]

end UV.SlabPhoton.FiniteHop

end

/-! The magnetic Wilson phase has norm one. Conjugating by a real distance function costs only the small weighted Schur norm of the change. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} (M : Mesh I) {s B : ℝ}
def weight (s : ℝ) (o : I) (i : I) : ℂ := (s*M.d i o : ℝ)
def tiltStep (s : ℝ) (o i j : I) := s*M.d i o-s*M.d j o

theorem weight_gap (hs : 0≤s) (o i j : I) : |tiltStep M s o i j|≤s*M.d i j := by
  unfold tiltStep
  have h₁ := mul_le_mul_of_nonneg_left (M.triangle i j o) hs
  have h₂ := mul_le_mul_of_nonneg_left (M.triangle j i o) hs
  rw [M.symm j i] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem exp_diff {x b : ℝ} (h0 : 0≤b) (hx : |x|≤b) :
    |Real.exp x-1| ≤ b*Real.exp b := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  apply abs_le.mpr
  constructor
  · have h := Real.add_one_le_exp x
    have hi := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr h0) h0
    nlinarith
  · have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at h
    nlinarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) h0,
      mul_le_mul_of_nonneg_right hu (Real.exp_pos x).le]

theorem exp_penny {d s : ℝ} (hd : 0≤d) (hs : 0≤s) (hu : s≤1) :
    s*d*Real.exp (s*d)*Real.exp (-3*d) ≤ s*Real.exp (-1*d) := by
  rw [mul_assoc,←Real.exp_add,show -1*d= -d by ring]
  calc
    _ ≤ s*Real.exp d*Real.exp (s*d+ -3*d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show d≤Real.exp d by linarith [Real.add_one_le_exp d]) hs)
        (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc,←Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hs

variable (hs : 0≤s) (hu : s≤1) (hB : 0≤B) {A : Mat I}
    (ha : ∀ i j, ‖A i j‖≤B*shell M 3 i j)
include hs hu hB ha
theorem conjugate_cost (o i j : I) :
    ‖(twist (weight M s o) A-A) i j‖≤(s*B)*shell M 1 i j := by
  have h := exp_diff (mul_nonneg hs (M.d0 i j)) (weight_gap M hs o i j)
  have h1 : ‖Complex.exp (weight M s o i-weight M s o j)-1‖≤s*M.d i j*Real.exp (s*M.d i j) := by
    unfold weight
    rw [←Complex.ofReal_sub,←Complex.ofReal_exp,←Complex.ofReal_one,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact h
  rw [Matrix.sub_apply,twist_apply,←sub_one_mul,norm_mul]
  apply (mul_le_mul h1 (ha i j) (norm_nonneg _) ((norm_nonneg _).trans h1)).trans
  simp only [shell_eq,decay]
  have hh := mul_le_mul_of_nonneg_left (exp_penny (M.d0 i j) hs hu)
    (mul_nonneg hB (mul_nonneg (M.r0 i) (M.r0 j)))
  linarith only [hh]

theorem conjugate_row (o i j : I) :
    ‖twist (weight M s o) A i j‖≤B*shell M 1 i j := by
  rw [twist_norm]
  change Real.exp (tiltStep M s o i j) * ‖A i j‖≤_
  apply (mul_le_mul_of_nonneg_left (ha i j) (Real.exp_pos _).le).trans
  simp only [shell_eq,decay]
  rw [mul_left_comm,mul_left_comm (Real.exp _),←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hB
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (M.r0 i) (M.r0 j))
  exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (weight_gap M hs o i j)).2,M.d0 i j])

end UV.SlabPhoton.FiniteHop

end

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
include hK hB

theorem middle_bound {A G : Mat I} (hh : Firm (1+A)) (hg : (1+A)*G=1)
    (hi : G*(1+A)=1) (h : ∀ i j, ‖A i j‖≤B*shell M 1 i j) (i j : I) :
    ‖(G-1) i j‖≤reserve B K * (M.r i*M.r j) := by
  have hi' := row_square M hr (h i)
  have hj' := row_square M hr (i:=j) (v:=fun u => A u j) (fun u =>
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

include hs hu hc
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
  rw [shell_eq,decay,neg_mul,Real.exp_neg,←mul_assoc,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact hh

end UV.SlabPhoton.FiniteHop

end

/-! Resolvent differences before tracing. Both placements of two Wilson variations and the contact difference enter with their exact signs. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]
def response (A : Mat I) (t : ℝ) := inverseAt A t*A

theorem inverse_right {A : Mat I} (h : Skew A) (t : ℝ) :
    inverseAt A t+(t:ℂ) • (inverseAt A t*A)=1 := by
  simpa only [compressedPencil,mul_add,mul_one,Matrix.mul_smul] using left_inverse h t

theorem inverse_left {A : Mat I} (h : Skew A) (t : ℝ) :
    inverseAt A t+(t:ℂ) • (A*inverseAt A t)=1 := by
  simpa only [compressedPencil,add_mul,one_mul,smul_mul_assoc] using right_inverse h t

theorem inverse_diff {A B : Mat I} (h : Skew A) (k : Skew B) (t : ℝ) :
    inverseAt B t - inverseAt A t =
      -(t:ℂ) • (inverseAt A t*(B-A)*inverseAt B t) := by
  have hx : compressedPencil A t - compressedPencil B t = -(t:ℂ) • (B-A) := by
    unfold compressedPencil
    rw [neg_smul,smul_sub]
    abel
  rw [←smul_mul_assoc,←Matrix.mul_smul,←hx,mul_sub,sub_mul,left_inverse h,
    Matrix.mul_assoc,right_inverse k,mul_one,one_mul]

theorem response_diff {A B : Mat I} (h : Skew A) (k : Skew B) (t : ℝ) :
    response B t - response A t = inverseAt A t*(B-A)*inverseAt B t := by
  unfold response
  have he : B*inverseAt B t = inverseAt B t*B := by
    have hx : B*compressedPencil B t=compressedPencil B t*B := by
      simp only [compressedPencil,mul_add,add_mul,mul_one,one_mul,Matrix.mul_smul,smul_mul_assoc]
    calc
      _ = (inverseAt B t*compressedPencil B t)*(B*inverseAt B t) := by rw [left_inverse k,one_mul]
      _ = _ := by rw [←Matrix.mul_assoc,Matrix.mul_assoc _ _ B,←hx,←Matrix.mul_assoc,
        Matrix.mul_assoc,right_inverse k,mul_one]
  have hc := congrArg (fun x : Mat I => x*(inverseAt B t*B)) (inverse_right h t)
  have hd := congrArg (fun x : Mat I => inverseAt A t*A*x) (inverse_right k t)
  dsimp only at hc hd
  rw [add_mul,smul_mul_assoc,one_mul] at hc
  rw [mul_add,Matrix.mul_smul,mul_one] at hd
  rw [mul_sub,sub_mul,Matrix.mul_assoc _ B,he]
  calc
    _ = (inverseAt A t*(inverseAt B t*B)+(t:ℂ) • (inverseAt A t*A*(inverseAt B t*B))) -
        (inverseAt A t*A*inverseAt B t + (t:ℂ) • (inverseAt A t*A*(inverseAt B t*B))) := by
      rw [hc,hd]
    _ = _ := by abel

def double (D J : Mat I) := D*J*D

theorem response_expand {A B : Mat I} (h : Skew A) (k : Skew B) (t : ℝ) :
    response B t - response A t =
      inverseAt A t*((B-A)-(t:ℂ) • double (B-A) (inverseAt B t))*inverseAt A t := by
  have hh := inverse_diff k h t
  rw [show A-B= -(B-A) by abel,mul_neg,neg_mul,smul_neg,neg_smul,neg_neg] at hh
  rw [response_diff h k]
  unfold double
  conv_rhs => rw [mul_sub,sub_mul,Matrix.mul_smul,smul_mul_assoc]
  have hc := congrArg (fun x : Mat I => inverseAt A t*(B-A)*x) hh
  dsimp only at hc
  rw [mul_sub,Matrix.mul_smul] at hc
  simp only [Matrix.mul_assoc] at hc ⊢
  rw [←hc]
  abel

end UV.SlabPhoton.FiniteHop

end

/-! Radial formula with a separate unitary gauge chosen at each rooted diagonal entry. A bound uniform in the radial parameter controls the complete log determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

def gap (A B C : Mat I) (t : ℝ) : Mat I :=
  (response B t-response A t)+(response C t-response A t)

theorem gap_expand {A B C : Mat I} (h : Skew A) (k : Skew B) (l : Skew C) (t : ℝ) :
    gap A B C t = inverseAt A t*(((B-A)+(C-A))-
      ((t:ℂ) • double (B-A) (inverseAt B t)+(t:ℂ) • double (C-A) (inverseAt C t)))*inverseAt A t := by
  rw [gap,response_expand h k,response_expand h l,←add_mul,←mul_add]
  congr 2
  abel

def difference (A B C : Mat I) (t : ℝ) :=
   (radial B t-radial A t)+(radial C t-radial A t)

theorem diff_deriv {A B C : Mat I} (h : Skew A) (k : Skew B) (l : Skew C) (t : ℝ) :
    HasDerivAt (difference A B C) (gap A B C t).trace.re t := by
  simpa only [gap,response,trace_add,trace_sub,Complex.add_re,Complex.sub_re] using
    ((radial_deriv k t).sub (radial_deriv h t)).fun_add ((radial_deriv l t).sub (radial_deriv h t))

theorem gap_twist {A B C : Mat I} (k : Skew B) (l : Skew C)
    (p q : I → ℂ) (hp : ∀ i,conj (p i)= -p i) (hq : ∀ i,conj (q i)= -q i) (t : ℝ) (i : I) :
    gap A (twist p B) (twist q C) t i i=gap A B C t i i := by
  simp only [gap,response,Matrix.add_apply,Matrix.sub_apply,
    root_invariant p k hp,root_invariant q l hq]

theorem reduce_central {A B C : Mat I} (h : Skew A) (k : Skew B) (l : Skew C)
    {f : I → ℝ} (he : ∀ (t : ℝ), t∈Icc (0:ℝ) 1 → ∀ i, ‖gap A B C t i i‖ ≤ f i) :
    |radial B 1+radial C 1-2*radial A 1| ≤ ∑ i,f i := by
  have hh : ‖difference A B C 1 - difference A B C 0‖ ≤ ∑ i,f i := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f':=fun t => (gap A B C t).trace.re)
      (fun t _ => (diff_deriv h k l t).hasDerivWithinAt)
    intro t ht
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum
      fun i _ => he t (Ico_subset_Icc_self ht) i))
  rw [Real.norm_eq_abs,difference,difference,show radial A 0=0 by simp [radial,compressedPencil],
    show radial B 0=0 by simp [radial,compressedPencil],show radial C 0=0 by simp [radial,compressedPencil]] at hh
  convert hh using 2
  ring

end UV.SlabPhoton.FiniteHop

end

/-! Entrywise domination before any integrations. The mixed pair budget includes both orderings, including repetitions on a single edge. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

abbrev Table (I : Type) := Matrix I I ℝ
variable {I : Type} {A B : Mat I} {P Q : Table I}
def Below (A : Mat I) (P : Table I) := ∀ i j, ‖A i j‖≤P i j

theorem Below.nonneg (h : Below A P) (i j : I) : 0≤P i j :=
  (norm_nonneg _).trans (h i j)

theorem Below.add (h : Below A P) (g : Below B Q) : Below (A+B) (P+Q) := by
  intro i j
  rw [Matrix.add_apply,Matrix.add_apply]
  exact (norm_add_le ..).trans (add_le_add (h i j) (g i j))

theorem Below.sub (h : Below A P) (g : Below B Q) : Below (A-B) (P+Q) := by
  intro i j
  rw [Matrix.sub_apply,Matrix.add_apply]
  exact (norm_sub_le ..).trans (add_le_add (h i j) (g i j))

theorem Below.scale (h : Below A P) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    Below ((t:ℂ) • A) P := by
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (h i j)

variable [Fintype I]
theorem Below.mul (h : Below A P) (g : Below B Q) : Below (A*B) (P*Q) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply (norm_sum_le ..).trans
  exact Finset.sum_le_sum fun k _ => (norm_mul ..).le.trans
    (mul_le_mul (h i k) (g k j) (norm_nonneg _) (h.nonneg i k))

theorem double_budget {K : Table I} (hk : ∀ i j,0≤K i j) (hq : ∀ i j,0≤Q i j)
    (ha : ∀ i j, ‖A i j‖^2≤K i j*Q i j)
    (hb : Below B P) : Below (double A B) (K*P*Q+Q*P*K) := by
  intro i j
  simp only [double,Matrix.add_apply,Matrix.mul_apply,Finset.sum_mul,←Finset.sum_add_distrib]
  apply (norm_sum_le ..).trans
  refine Finset.sum_le_sum fun k _ => (norm_sum_le ..).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_mul,norm_mul]
  have hh : ‖A i l‖*‖A k j‖ ≤ K i l*Q k j + Q i l*K k j := by
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg (hk ..) (hq ..)) (mul_nonneg (hq ..) (hk ..)))
    rw [mul_pow]
    apply (mul_le_mul (ha i l) (ha k j) (sq_nonneg _) (mul_nonneg (hk ..) (hq ..))).trans
    nlinarith only [sq_nonneg (K i l*Q k j),sq_nonneg (Q i l*K k j),
      mul_nonneg (mul_nonneg (hk i l) (hq k j)) (mul_nonneg (hq i l) (hk k j))]
  have hr := mul_le_mul (hb l k) hh (by positivity) (hb.nonneg l k)
  linarith only [hr]

end UV.SlabPhoton.FiniteHop

end

/-! Assemble the three radial matrix estimates under independent gauge corrections on the two varied fields. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

def limitTable (R K Q : Table I) : Table I :=
  R*Q*R+((R*K*R)*Q*R+R*Q*(R*K*R))+((R*K*R)*Q*R+R*Q*(R*K*R))

theorem bound_gap {A B C : Mat I} (ha : Skew A) (hb : Skew B) (hc : Skew C)
    {R K Q : Table I} {t : ℝ} (ht : t∈Icc (0:ℝ) 1)
    (ia : Below (inverseAt A t) R) (ib : Below (inverseAt B t) R)
    (ic : Below (inverseAt C t) R) (hk : ∀ i j,0≤K i j)
    (h₁ : ∀ i j, ‖(B-A) i j‖^2≤K i j*Q i j)
    (h₂ : ∀ i j, ‖(C-A) i j‖^2≤K i j*Q i j)
    (h₃ : Below ((B-A)+(C-A)) Q) :
    Below (gap A B C t) (limitTable R K Q) := by
  have h₄ := (double_budget hk h₃.nonneg h₁ ib).scale ht
  have h₅ := (double_budget hk h₃.nonneg h₂ ic).scale ht
  have hh := (ia.mul (h₃.sub (h₄.add h₅))).mul ia
  rw [gap_expand ha hb hc]
  convert hh using 1
  simp only [limitTable,mul_add,add_mul,Matrix.mul_assoc,add_assoc]

def resolvent (M : Mesh I) (s b K : ℝ) : Table I := 1 + reserve b K • shell M s

theorem below_R (M : Mesh I) {s b K : ℝ} (hK : 0≤K) (hr : Row M 1 K)
    (hb : 0≤b) (hs : 0≤s) (hu : s≤1) (hc : s*b*K≤1/2)
    {A : Mat I} (ha : ∀ i j, ‖A i j‖≤b*shell M 3 i j)
    (h : Skew A) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    Below (inverseAt A t) (resolvent M s b K) := by
  have hh : Below (inverseAt A t-1) (reserve b K • shell M s) :=
    inverse_bound M hK hr hb hs hu hc ha h ht
  have hi : Below (1 : Mat I) 1 := by
    intro i j
    by_cases h : i=j <;> simp [h,one_apply]
  rw [show inverseAt A t=1+(inverseAt A t-1) by abel]
  exact hi.add hh

theorem phase_budget (M : Mesh I) {s b K : ℝ} (hK : 0≤K) (hr : Row M 1 K)
    (hb : 0≤b) (hs : 0≤s) (hu : s≤1) (hc : s*b*K≤1/2)
    {A : Mat I} (ha : ∀ i j, ‖A i j‖≤b*shell M 3 i j) (h : Skew A)
    {p : I → ℂ} (hp : ∀ i,conj (p i)= -p i)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    Below (inverseAt (twist p A) t) (resolvent M s b K) := by
  apply below_R M hK hr hb hs hu hc _ (twist_skew p h hp) ht
  have hh (i) : (p i).re=0 := by
    have hv := congrArg Complex.re (hp i)
    rw [Complex.conj_re,Complex.neg_re] at hv
    linarith
  intro i j
  rw [twist_norm,hh,hh,sub_zero,Real.exp_zero,one_mul]
  exact ha i j

end UV.SlabPhoton.FiniteHop

end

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

end

/-! Average a marked matrix between two charged strings. The direction is always measured in the same volume convention as the kinetic form. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I Y : Type} [Fintype I] [MeasurableSpace Y]
   {ν : Measure Y} {M : Mesh I} {a : ℝ} {o : I} {C : ℝ}
   {P R : Table I} {u v : ℝ} {Q : Y → Table I}
def Mirror (S : Table I) := ∀ i j,S j i=S i j

structure Budget (ν : Measure Y) (M : Mesh I) (a : ℝ) (o : I) (C : ℝ)
    (Q : Y → Table I) : Prop where
  pos : 0≤C
  int : ∀ i j, Integrable (fun y => Q y i j) ν
  price : ∀ i j,(∫ y,Q y i j ∂ν)≤C*reach M a o i*reach M a o j

theorem sandwich_expand (P Q R : Table I) (o : I) :
    (P*Q*R) o o=∑ j,∑ i, (P o i*Q i j)*R j o := by
  simp only [Matrix.mul_apply,Finset.sum_mul]

theorem average (hp : Paid M a P u) (hr : Paid M a R v) (hs : Mirror R)
    (h : Budget ν M a o C Q) :
    Integrable (fun y => (P*Q y*R) o o) ν ∧
    (∫ y,(P*Q y*R) o o ∂ν)≤u*v*C*M.r o^2 := by
  have hi (j i : I) : Integrable (fun y => (P o i*Q y i j)*R j o) ν :=
    ((h.int i j).const_mul _).mul_const _
  have hj (j : I) : Integrable (fun y => ∑ i,(P o i*Q y i j)*R j o) ν :=
    integrable_finset_sum _ fun i _ => hi j i
  simp only [sandwich_expand]
  refine ⟨integrable_finset_sum _ fun j _ => hj j,?_⟩
  rw [integral_finset_sum _ (fun j _ => hj j)]
  have hc : 0≤C := h.pos
  have hr0 : 0≤∑ i,R o i*reach M a o i := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hr.nn o i) (mul_nonneg (Real.exp_pos _).le (M.r0 _))
  have hprod := mul_le_mul_of_nonneg_right
    (mul_le_mul (hp.pay o) (hr.pay o) hr0 (mul_nonneg hp.pos (M.r0 _))) hc
  apply le_trans _ (hprod.trans_eq (by ring))
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_finset_sum _ (fun i _ => hi j i),Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_mul_const,integral_const_mul,hs o j]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.price i j) (hp.nn o i)) (hr.nn o j)).trans_eq
  ring

def bill (u v : ℝ) := u*u+(v*u+u*v)+(v*u+u*v)

theorem integrated_bound {K : Table I} (hp : Paid M a P u) (hs : Mirror P)
    (hr : Paid M a (P*K*P) v) (hs' : Mirror (P*K*P))
    (h : Budget ν M a o C Q) :
    Integrable (fun y => limitTable P K (Q y) o o) ν ∧
    (∫ y,limitTable P K (Q y) o o ∂ν)≤bill u v*C*M.r o^2 := by
  obtain ⟨h₁,b₁⟩ := average hp hp hs h
  obtain ⟨h₂,b₂⟩ := average hr hp hs h
  obtain ⟨h₃,b₃⟩ := average hp hr hs' h
  simp only [limitTable,Matrix.add_apply]
  refine ⟨(h₁.add (h₂.add h₃)).add (h₂.add h₃),?_⟩
  have hi : Integrable (fun y => (P*K*P*Q y*P) o o + (P*Q y*(P*K*P)) o o) ν := h₂.add h₃
  have hj : Integrable (fun y => (P*Q y*P) o o + ((P*K*P*Q y*P) o o + (P*Q y*(P*K*P)) o o)) ν := h₁.add hi
  rw [integral_add hj hi,integral_add h₁ hi,
    integral_add h₂ h₃]
  unfold bill
  linarith

end UV.SlabPhoton.FiniteHop

end

/-! Uniform constants for the radial argument. The Schur exponent is chosen from the kernel and mass alone. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

structure Rates where
  b : ℝ
  K : ℝ
  s : ℝ
  H : ℝ
  b0 : 0≤b
  K0 : 0≤K
  s0 : 0<s
  s1 : s≤1
  pert : s*b*K ≤ 1/2
  H0 : 0≤H

def scaleRate (b K : ℝ) := (2*(1+b*K))⁻¹
omit [Fintype I] [DecidableEq I] in
theorem exists_rate {b K : ℝ} (hb : 0≤b) (hK : 0≤K) :
    0<scaleRate b K ∧ scaleRate b K≤1 ∧ scaleRate b K*b*K≤1/2 := by
  unfold scaleRate
  refine ⟨by positivity,inv_le_one_of_one_le₀ (by nlinarith),?_⟩
  rw [mul_assoc,mul_comm (2*(1+b*K))⁻¹,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith

variable (D : Rates) (M : Mesh I)
def bare := D.b • shell M 3
def dressed := resolvent M D.s D.b D.K
def single := 1+reserve D.b D.K*D.H
def pair := single D*(D.b*D.H)*single D
def rate := bill (single D) (pair D)

omit [Fintype I] [DecidableEq I] in
theorem rate_nonneg : 0≤rate D := by
  have h₁ := reserve_pos D.b0 D.K0
  have h₂ := D.b0
  have h₃ := D.H0
  unfold rate bill pair single
  positivity

omit [DecidableEq I] in
theorem paid_bare (hH : Row M (D.s/2) D.H) :
    Paid M (D.s/2) (bare D M) (D.b*D.H) :=
  (paid_shell D.H0 (row_weaken M hH (show D.s/2 ≤ 3-D.s/2 by linarith [D.s1]))).scale D.b0

theorem paid_dressed (hH : Row M (D.s/2) D.H) :
    Paid M (D.s/2) (dressed D M) (single D) :=
  (paid_one M _).add ((paid_shell D.H0
    (row_weaken M hH (show D.s/2≤D.s-D.s/2 by linarith))).scale
      (reserve_pos D.b0 D.K0))

theorem paid_pair (hH : Row M (D.s/2) D.H) :
    Paid M (D.s/2) (dressed D M*bare D M*dressed D M) (pair D) := by
  have h := paid_dressed D M hH
  have h' := half_pos D.s0
  exact (h.mul (paid_bare D M hH) h'.le).mul h h'.le

omit [Fintype I] in
theorem mirror_dressed : Mirror (dressed D M) := by
  intro i j
  simp only [dressed,resolvent,Matrix.add_apply,Matrix.smul_apply,shell_symm M D.s i j,
    Matrix.one_apply]
  by_cases h : i=j
  · subst j;rfl
  rw [if_neg (Ne.symm h),if_neg h]

theorem mirror_pair : Mirror (dressed D M*bare D M*dressed D M) := by
  let S := dressed D M
  let P := bare D M
  have h : Sᵀ=S := by ext i j;exact mirror_dressed D M i j
  have k : Pᵀ=P := by
    ext i j
    simp only [P,bare,Matrix.transpose_apply,Matrix.smul_apply,shell_symm M 3 i j]
  have he : (S*P*S)ᵀ=S*P*S := by
    rw [transpose_mul,transpose_mul,h,k,Matrix.mul_assoc]
  intro i j
  exact congrArg (fun x : Table I => x i j) he

end UV.SlabPhoton.FiniteHop

end

/-! The finite proof chooses one translate of each cubature. The determinant applies to a single common translate, while conjugations may depend on the root. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {D : Rates} {M : Mesh I}
    {A B C : Mat I}

structure Sized (D : Rates) (M : Mesh I) (A : Mat I) : Prop where
  skew : Skew A
  below : Below A (bare D M)

def pureGauge (p : I → ℂ) := ∀ i, conj (p i)= -p i

def Anchored (D : Rates) (M : Mesh I) (A B C : Mat I) (Q : Table I) :=
  ∃ p : I → ℂ, pureGauge p ∧
    (∀ i j,‖(twist p B-A) i j‖^2≤bare D M i j*Q i j) ∧
    (∀ i j,‖(twist (-p) C-A) i j‖^2≤bare D M i j*Q i j) ∧
    Below ((twist p B-A)+(twist (-p) C-A)) Q

theorem rooted_gap (hK : Row M 1 D.K) (ha : Sized D M A)
    (hb : Sized D M B) (hc : Sized D M C) {Q : Table I}
    (h : Anchored D M A B C Q) (o : I) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    ‖gap A B C t o o‖≤limitTable (dressed D M) (bare D M) Q o o := by
  obtain ⟨p,hp,h₁,h₂,h₃⟩ := h
  have hq : pureGauge (-p) := fun i => by rw [Pi.neg_apply,map_neg,hp i]
  have ia := below_R M D.K0 hK D.b0 D.s0.le D.s1 D.pert ha.below ha.skew ht
  have ib := phase_budget M D.K0 hK D.b0 D.s0.le D.s1 D.pert hb.below hb.skew hp ht
  have ic := phase_budget M D.K0 hK D.b0 D.s0.le D.s1 D.pert hc.below hc.skew hq ht
  rw [←gap_twist hb.skew hc.skew p (-p) hp hq]
  exact bound_gap ha.skew (twist_skew p hb.skew hp) (twist_skew (-p) hc.skew hq)
    ht ia ib ic ha.below.nonneg h₁ h₂ h₃ o o

variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {L : ℝ} {W : I → Y → Table I}
theorem one_shift (hp : ν ≠ 0) (hH : Row M (D.s/2) D.H)
    (hs : (∑ i,M.r i^2)=4*ν.real univ)
    (hw : ∀ i, Budget ν M (D.s/2) i L (W i)) :
    ∃ y,(∑ i,limitTable (dressed D M) (bare D M) (W i y) i i)≤4*rate D*L := by
  let f (i : I) (y : Y) := limitTable (dressed D M) (bare D M) (W i y) i i
  have h (i : I) : Integrable (f i) ν ∧ (∫ y,f i y ∂ν)≤ rate D*L*M.r i^2 :=
    integrated_bound (paid_dressed D M hH) (mirror_dressed D M)
      (paid_pair D M hH) (mirror_pair D M) (hw i)
  obtain ⟨y,hy⟩ := exists_le_average hp (integrable_finset_sum Finset.univ
    (f:=f) (fun i _ => (h i).1))
  refine ⟨y,hy.trans ?_⟩
  rw [average_eq,smul_eq_mul,integral_finset_sum _ (fun i _ => (h i).1)]
  haveI : NeZero ν := ⟨hp⟩
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => (h i).2))
    (inv_nonneg.mpr measureReal_nonneg)).trans_eq
  rw [←Finset.mul_sum,hs]
  have hn : ν.real univ ≠ 0 := measureReal_univ_ne_zero
  field_simp

theorem shift_estimate (hp : ν ≠ 0) (hK : Row M 1 D.K) (hH : Row M (D.s/2) D.H)
    (hs : (∑ i,M.r i^2)=4*ν.real univ) (hw : ∀ i, Budget ν M (D.s/2) i L (W i))
    {U V X : Y → Mat I}
    (h : ∀ y,Sized D M (U y) ∧ Sized D M (V y) ∧ Sized D M (X y) ∧
      ∀ i, Anchored D M (U y) (V y) (X y) (W i y)) :
    ∃ y, |radial (V y) 1+radial (X y) 1-2*radial (U y) 1|≤4*rate D*L := by
  obtain ⟨y,hy⟩ := one_shift hp hH hs hw
  obtain ⟨ha,hb,hc,hh⟩ := h y
  exact ⟨y,(reduce_central ha.skew hb.skew hc.skew
    (fun _ ht i => rooted_gap hK ha hb hc (hh i) i ht)).trans hy⟩

end UV.SlabPhoton.FiniteHop

end

/-! Physical periodic distance on the four-dimensional locked chart. Lifts need not stay inside the chosen cell. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

abbrev V := OSFourSpace
abbrev Frame := NormalReciprocalBasis
abbrev Net (b : Frame) := NormalReciprocalLattice b
variable (b : Frame)
def sep (x y : V) := Metric.infDist (x-y) ((Net b) : Set V)

theorem sep_pos (x y : V) : 0≤sep b x y := Metric.infDist_nonneg
theorem sep_self (x : V) : sep b x x=0 := by
  exact Metric.infDist_zero_of_mem (by rw [sub_self]; exact Submodule.zero_mem _)
theorem sep_cont : Continuous (fun p : V × V => sep b p.1 p.2) :=
  (Metric.continuous_infDist_pt _).comp (continuous_fst.sub continuous_snd)

theorem sep_le (x y : V) (w : Net b) :
    sep b x y ≤ ‖(w:V)+(y-x)‖ := by
  apply (Metric.infDist_le_dist_of_mem (x:=x-y) (s:=(Net b : Set V)) w.property).trans_eq
  rw [dist_comm,dist_eq_norm]
  congr 1
  abel

theorem short (x y : V) : ∃ w : Net b,sep b x y=‖(w:V)+(y-x)‖ := by
  have hc : IsClosed ((Net b) : Set V) :=
    by change IsClosed ((Net b).toAddSubgroup : Set V); exact AddSubgroup.isClosed_of_discrete
  obtain ⟨w,hw,he⟩ := hc.exists_infDist_eq_dist ⟨0,Submodule.zero_mem _⟩ (x-y)
  refine ⟨⟨w,hw⟩,he.trans ?_⟩
  rw [dist_comm,dist_eq_norm]
  congr 1
  change w-(x-y)=w+(y-x)
  abel

theorem sep_symm (x y : V) : sep b x y=sep b y x := by
  have h (a c : V) : sep b a c ≤ sep b c a := by
    obtain ⟨w,hw⟩ := short b c a
    rw [hw,←norm_neg]
    apply (sep_le b a c (-w)).trans_eq
    rw [Submodule.coe_neg]
    congr 1
    abel
  exact le_antisymm (h x y) (h y x)

theorem sep_tri (x y z : V) : sep b x z≤sep b x y+sep b y z := by
  obtain ⟨u,hu⟩ := short b x y
  obtain ⟨v,hv⟩ := short b y z
  rw [hu,hv]
  apply (sep_le b x z (u+v)).trans
  rw [Submodule.coe_add,show (u:V)+v+(z-x)=((u:V)+(y-x))+((v:V)+(z-y)) by abel]
  exact norm_add_le ..

end UV.SlabPhoton.Periodic

end

/-! The normalized preparation uses the full physical volume. Unfolding and shifting this cell are exact measure identities. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

variable (b : Frame)

theorem unfold_cell (f : V → ℝ≥0∞) (hf : Measurable f) (d : V) :
    (∫⁻ x, ∑' w : Net b,f ((w:V)+x+d) ∂cellVolume b)=∫⁻ z,f z := by
  rw [lintegral_tsum (f:=fun (w : Net b) (x : V) => f ((w:V)+x+d))
    (fun w => (hf.comp ((measurable_const.add measurable_id).add_const d)).aemeasurable)]
  letI : MeasurableVAdd (Net b) V :=
    inferInstanceAs (MeasurableVAdd (Net b).toAddSubgroup V)
  letI : VAddInvariantMeasure (Net b) V volume :=
    inferInstanceAs (VAddInvariantMeasure (Net b).toAddSubgroup V volume)
  exact ((ZSpan.isAddFundamentalDomain b volume).lintegral_eq_tsum''
    (fun z => f (z+d))).symm.trans (lintegral_add_right_eq_self _ d)

theorem cell_ne : cellVolume b≠0 := by
  letI : VAddInvariantMeasure (Net b) V volume :=
    inferInstanceAs (VAddInvariantMeasure (Net b).toAddSubgroup V volume)
  intro h
  have he := congrArg (fun ν : Measure V => ν univ) h
  simp only [cellVolume,Measure.restrict_apply_univ,Measure.coe_zero,Pi.zero_apply] at he
  exact (ZSpan.isAddFundamentalDomain b volume).measure_ne_zero
    (NeZero.ne (volume : Measure V)) he

theorem cell_pos : 0 < (cellVolume b).real univ := by
  haveI : NeZero (cellVolume b) := ⟨cell_ne b⟩
  exact measureReal_univ_pos

theorem cell_hit (x : V) (w : Net b) :
    ((w:V)+x ∈ ZSpan.fundamentalDomain b) ↔ w= -ZSpan.floor b x :=
  ZSpan.vadd_mem_fundamentalDomain b w x

theorem select_image (x : V) : (((-ZSpan.floor b x : Net b) : V)+x)=ZSpan.fract b x := by
  rw [ZSpan.fract_apply,Submodule.coe_neg];abel

theorem fold_cell (f : V → ℝ≥0∞) (x : V) :
    (∑' w : Net b,(ZSpan.fundamentalDomain b).indicator f ((w:V)+x)) = f (ZSpan.fract b x) := by
  rw [tsum_eq_single (-ZSpan.floor b x)]
  · rw [select_image,indicator_of_mem (ZSpan.fract_mem_fundamentalDomain b x)]
  intro w hw
  exact indicator_of_notMem (mt (cell_hit b x w).mp hw) _

theorem fract_meas : Measurable (ZSpan.fract b) := by
  intro S hs
  change MeasurableSet S at hs
  have he : (ZSpan.fract b) ⁻¹' S =
      ⋃ w : Net b,(fun x => (w:V)+x) ⁻¹' (ZSpan.fundamentalDomain b ∩ S) := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,cell_hit,exists_eq_left,select_image]
  rw [he]
  exact MeasurableSet.iUnion fun _ => ((ZSpan.fundamentalDomain_measurableSet b).inter hs).preimage
    (measurable_const.add measurable_id)

theorem roll (d : V) :
    MeasurePreserving (fun x => ZSpan.fract b (x+d)) (cellVolume b) (cellVolume b) := by
  have hm : Measurable (fun x : V => ZSpan.fract b (x+d)) := (fract_meas b).comp (measurable_id.add_const d)
  refine ⟨hm,?_⟩
  ext S hs
  let f := S.indicator (fun _ : V => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hs
  have hh := unfold_cell b ((ZSpan.fundamentalDomain b).indicator f)
    (hf.indicator (ZSpan.fundamentalDomain_measurableSet b)) d
  simp_rw [add_assoc,fold_cell] at hh
  rw [lintegral_indicator (ZSpan.fundamentalDomain_measurableSet b)] at hh
  change (∫⁻ x,f (ZSpan.fract b (x+d)) ∂cellVolume b)=∫⁻ x,f x ∂cellVolume b at hh
  rw [←lintegral_map hf hm] at hh
  simpa [f,lintegral_indicator hs] using hh

end UV.SlabPhoton.Periodic

end

/-! One integrable radial majorant for every spatial period. Unfolding bounds a row by a full-cover integral independently of the volume. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

def fade (s : ℝ) (x : V) := Real.exp (-s*‖x‖)
def mass (s : ℝ) := ∫ x,fade s x
theorem mass_nonneg (s : ℝ) : 0≤mass s := integral_nonneg fun _ => (Real.exp_pos _).le
theorem fade_cont (s : ℝ) : Continuous (fade s) := by unfold fade;fun_prop
theorem fade_int {s : ℝ} (hs : 0<s) : Integrable (fade s) := by
  apply (integrable_fun_norm_addHaar (E:=V) volume (f:=fun r => Real.exp (-s*r))).mpr
  simpa only [V,OSFourSpace,finrank_euclideanSpace,Fintype.card_fin,Nat.reduceSub,smul_eq_mul,
    Real.rpow_natCast,Real.rpow_one] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=((3:ℕ):ℝ)) (by norm_num)
      (by norm_num) hs)

variable (b : Frame)
theorem sep_shift {s : ℝ} (hs : 0<s) (x : V) :
    Integrable (fun y => Real.exp (-s*sep b x y)) (cellVolume b) ∧
    (∫ y,Real.exp (-s*sep b x y) ∂cellVolume b) ≤ mass s := by
  have hm : Continuous (fun y => Real.exp (-s*sep b x y)) :=
    (continuous_const.mul ((sep_cont b).comp (continuous_const.prodMk continuous_id))).rexp
  have hi : Integrable (fun y => Real.exp (-s*sep b x y)) (cellVolume b) :=
    (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ (fun y => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sep_pos b x y))))
  refine ⟨hi,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (mass_nonneg _)).mp
  rw [mass,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ofReal_integral_eq_lintegral_ofReal (fade_int hs) (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ←unfold_cell b _ (fade_cont s).measurable.ennreal_ofReal (-x)]
  apply lintegral_mono
  intro y
  obtain ⟨w,hw⟩ := short b x y
  apply le_trans _ (ENNReal.le_tsum w)
  simp only [hw,fade,sub_eq_add_neg,add_assoc,le_refl]

end UV.SlabPhoton.Periodic

end

/-! Packing of disjoint unit balls gives a uniform sum at every translated lattice center, independent of the cell or mesh. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

open Metric
def Spaced (b : Frame) := ∀ w : Net b,w≠0 → 2≤‖(w:V)‖
def ballMass := (volume : Measure V).real (ball 0 1)
def ceiling (s : ℝ) := (Real.exp s*mass s)/ballMass
theorem ball_pos : 0<ballMass := ENNReal.toReal_pos (measure_ball_pos volume (0:V) (show (0:ℝ)<1 by norm_num)).ne' measure_ball_lt_top.ne
theorem ceiling_nonneg (s : ℝ) : 0≤ceiling s :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le (mass_nonneg _)) ball_pos.le

variable {b : Frame} (hb : Spaced b) {s : ℝ} (hs : 0<s) (z : V)
def piece (s : ℝ) (p : V) := (ball p 1).indicator (fun _ => fade s p)

theorem piece_int (p : V) : Integrable (piece s p) :=
  (integrableOn_const (s:=ball p 1) (C:=fade s p) measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
theorem piece_value (p : V) : (∫ x,piece s p x)=fade s p*ballMass := by
  rw [piece,integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,mul_comm]
  unfold ballMass
  have he : ball (0:V) 1 = (fun x => p+x) ⁻¹' ball p 1 := by
    ext x
    simp only [mem_ball,mem_preimage,dist_eq_norm,sub_zero,add_sub_cancel_left]
  rw [he,measureReal_def,measureReal_def,measure_preimage_add]

include hb hs
theorem packing (S : Finset (Net b)) : (∑ w∈S,fade s ((w:V)+z)) ≤ ceiling s := by
  classical
  let p := fun w : Net b => (w:V)+z
  have h (x : V) : (∑ w∈S, piece s (p w) x) ≤ Real.exp s*fade s x := by
    by_cases hh : ∃ w∈S,x∈ball (p w) 1
    · obtain ⟨w,hw,hx⟩ := hh
      rw [Finset.sum_eq_single_of_mem w hw]
      · rw [piece,indicator_of_mem hx,fade,fade,←Real.exp_add,Real.exp_le_exp]
        have ht := dist_triangle x (p w) 0
        rw [dist_zero_right,dist_zero_right] at ht
        nlinarith [mem_ball.mp hx]
      intro v _ hv
      apply indicator_of_notMem
      intro hy
      have hd := hb (w-v) (sub_ne_zero.mpr (Ne.symm hv))
      have he : dist (p w) (p v)=‖((w-v : Net b):V)‖ := by
        rw [dist_eq_norm,Submodule.coe_sub]
        unfold p;rw [add_sub_add_right_eq_sub]
      have ht := dist_triangle (p w) x (p v)
      rw [he,dist_comm (p w)] at ht
      linarith [mem_ball.mp hy,mem_ball.mp hx]
    push Not at hh
    rw [Finset.sum_eq_zero (f:=fun w => piece s (p w) x) fun w hw => indicator_of_notMem (hh w hw) _]
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have ha := integral_mono
    (integrable_finset_sum S fun w _ => piece_int (s:=s) (p w)) ((fade_int hs).const_mul _) h
  rw [integral_finset_sum S (fun w _ => piece_int _),integral_const_mul] at ha
  simp_rw [piece_value] at ha
  rw [ceiling,le_div_iff₀ ball_pos,Finset.sum_mul]
  exact ha

theorem packed :
    Summable (fun w : Net b => fade s ((w:V)+z)) ∧
    (∑' w : Net b,fade s ((w:V)+z))≤ceiling s := by
  have h := summable_of_sum_le (f:=fun w : Net b => fade s ((w:V)+z))
    (fun _ => (Real.exp_pos _).le) (packing hb hs z)
  exact ⟨h,le_of_tendsto h.hasSum (Eventually.of_forall (packing hb hs z))⟩

end UV.SlabPhoton.Periodic

end

/-! A Gaussian row and its displacement moments are summable over all winding images. The envelope preserves the physical width in the determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

open Real UV.BoundedHop
variable {b : Frame} {a : ℝ}
def peak (a : ℝ) := exp (25*a^2) / ((4*π*a^2)^2*a^2)
def pixels (a : ℝ) := peak a * ceiling 1

theorem peak_nonneg (a : ℝ) : 0≤peak a := by unfold peak;positivity
theorem pixels_nonneg (a : ℝ) : 0≤pixels a := mul_nonneg (peak_nonneg _) (ceiling_nonneg _)

theorem lift_nn (a : ℝ) (v : V) : 0≤liftSize a v := by
  rw [liftSize,density_eq];positivity

theorem fade_major (ha : 0<a) (v : V) : liftSize a v≤peak a*fade 4 v := by
  let x := ‖v‖
  have h : x + -x^2/(4*a^2) ≤ 25*a^2 + -4*x := by
    field_simp
    nlinarith [sq_nonneg (x-10*a^2)]
  have hh : x * exp (-x^2/(4*a^2)) ≤ exp (25*a^2)*exp (-4*x) := by
    apply (mul_le_mul_of_nonneg_right (show x ≤ exp x by linarith [Real.add_one_le_exp x])
      (exp_pos _).le).trans
    rw [←exp_add,←exp_add]
    exact exp_le_exp.mpr h
  have hc : 0< (4*π*a^2)^2*a^2 := by positivity
  rw [liftSize,density_eq,peak,fade]
  convert div_le_div_of_nonneg_right hh hc.le using 1 <;> dsimp [x] <;> ring

def path (x y : V) (w : Net b) := (w:V)+(y-x)

theorem folded (hb : Spaced b) (ha : 0<a) (x y : V) :
    (∑' w : Net b, liftSize a (path x y w))≤pixels a * exp (-3*sep b x y) := by
  obtain ⟨hi,hv⟩ := packed hb (show (0:ℝ)<1 by norm_num) (y-x)
  let c := peak a*exp (-3*sep b x y)
  have hc : 0≤c := mul_nonneg (peak_nonneg _) (exp_pos _).le
  apply le_trans _ ((mul_le_mul_of_nonneg_left hv hc).trans_eq ?_)
  · rw [←tsum_mul_left]
    refine (lift_sum b ha (y-x)).tsum_le_tsum (fun w => ?_) (hi.mul_left c)
    apply (fade_major ha _).trans
    dsimp only [c]
    rw [mul_assoc,fade,fade,←exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (peak_nonneg _)
    unfold path
    linarith [sep_le b x y w]
  unfold pixels c
  ring

theorem folded_moment (hb : Spaced b) (ha : 0<a) (x y : V) (j : ℕ) :
    Summable (fun w : Net b => ‖path x y w‖^j*liftSize a (path x y w)) ∧
    (∑' w : Net b, ‖path x y w‖^j*liftSize a (path x y w))≤liftCost a j*pixels (2*a) := by
  have hh := (lift_sum b (show 0<2*a by positivity) (y-x)).mul_left (liftCost a j)
  have hp := hh.of_nonneg_of_le
    (fun w => mul_nonneg (pow_nonneg (norm_nonneg (path x y w)) j) (lift_nn a (path x y w)))
    (fun w => lift_moment ha j (path x y w))
  refine ⟨hp,(hp.tsum_le_tsum (fun w => lift_moment ha j (path x y w)) hh).trans ?_⟩
  rw [tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (lift_cost_pos ..)
  exact (folded hb (show 0<2*a by positivity) x y).trans (mul_le_of_le_one_right (pixels_nonneg _)
    (exp_le_one_iff.mpr (by nlinarith [sep_pos b x y])))

end UV.SlabPhoton.Periodic

end

/-! Exact integral of the spin operator norm in four Euclidean dimensions. This is half the Hilbert–Schmidt weight used for majorants. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

open Real
open scoped Matrix.Norms.L2Operator

theorem spin_norm {a : ℝ} (ha : 0<a) (x : V) :
    ‖spinKernel a x‖=‖x‖*density a x/(2*a^2) := by
  rw [spinKernel,norm_smul,Real.norm_of_nonneg (div_nonneg (density_pos ha _).le
    (by positivity)),wilson_slash_opnorm]
  ring

theorem power_constant {a : ℝ} (ha : 0<a) :
    ((4*a^2)⁻¹:ℝ)^(-(1+(3:ℝ)/2))=(2*a)^5 := by
  rw [Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv,
    show 4*a^2=(2*a)^2 by ring,←Real.rpow_natCast_mul (by positivity : 0≤2*a)]
  norm_num

theorem mass_identity {a : ℝ} (ha : 0<a) :
    Integrable (fun x => ‖spinKernel a x‖) ∧
    (∫ x,‖spinKernel a x‖)=3*Real.sqrt π/(4*a) := by
  have h := massless_gaussian_integral (d:=3) (b:=(4*a^2)⁻¹) (by norm_num) (by positivity)
  have hh : Real.Gamma (1+3/2)=3/4*Real.sqrt π := by
    rw [show (1:ℝ)+3/2=(1/2+1)+1 by norm_num,Gamma_add_one (by norm_num),
      Gamma_add_one (by norm_num),Gamma_one_half_eq]
    ring
  rw [power_constant ha,hh] at h
  norm_num only [show (3:ℝ)-2=1 by norm_num, Real.rpow_one] at h
  simp_rw [spin_norm ha]
  refine ⟨?_,?_⟩
  · simpa only [pow_one] using (density_moment ha 1).div_const (2*a^2)
  have h₁ (x : V) : ‖x‖*density a x/(2*a^2)=
      (‖x‖*Real.exp (-((4*a^2)⁻¹)*‖x‖^2))/((4*π*a^2)^2*(2*a^2)) := by
    rw [density_eq,show -‖x‖^2/(4*a^2)= -((4*a^2)⁻¹)*‖x‖^2 by ring]
    ring
  simp_rw [h₁]
  rw [integral_div,h]
  field_simp
  ring

end UV.SlabPhoton.Periodic

end

/-! The square physical torus has period 2πR and zero-mean frequencies k/R in the locked orthonormal frame. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

open Real UV.RelativeSoft
def frame {R : ℝ} (hr : 0<R) : Frame :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.unitsSMul
    (fun _ => Units.mk0 (2*π*R) (by positivity))

def physical {R : ℝ} (hr : 0<R) := ChordFrame.ofBasis (frame hr)
theorem physical_frame {R : ℝ} (hr : 0<R) : (physical hr).basis=frame hr := rfl

variable {R : ℝ} (hr : 0<R)
theorem frame_axis (i j : Fin 4) : frame hr i j=if j=i then (2*π*R) else 0 := by
  by_cases h : j=i <;> simp [frame,Module.Basis.unitsSMul_apply,Units.smul_def,
    EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply,h]

theorem grid (w : Net (frame hr)) (j : Fin 4) :
    ∃ n : ℤ,(w:V) j = n*(2*π*R) := by
  have hh (x : V) (hx : x ∈ Net (frame hr)) : ∃ n : ℤ,x j = n*(2*π*R) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      rw [frame_axis]
      split
      · exact ⟨1,by simp⟩
      · exact ⟨0,by simp⟩
    | zero => exact ⟨0,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨n,hn⟩ := hx
      obtain ⟨m,hm⟩ := hy
      exact ⟨n+m,by rw [PiLp.add_apply,hn,hm,Int.cast_add,add_mul]⟩
    | smul n x _ hx =>
      obtain ⟨m,hm⟩ := hx
      exact ⟨n*m,by rw [PiLp.smul_apply,zsmul_eq_mul,hm,Int.cast_mul,←mul_assoc (n:ℝ)]⟩
  exact hh w w.property

theorem period_gap (h : 1≤R) : Spaced (frame hr) := by
  intro w hw
  obtain ⟨j,hj⟩ : ∃ j : Fin 4, (w:V) j ≠ 0 := by
    by_contra! he
    apply hw
    ext i
    exact he i
  obtain ⟨n,hn⟩ := grid hr w j
  have hu : 1 ≤ |(n:ℝ)| := by
    have hne : n≠0 := by intro he; apply hj; simp [hn,he]
    exact_mod_cast Int.one_le_abs hne
  apply le_trans _ (PiLp.norm_apply_le (w:V) j)
  rw [Real.norm_eq_abs,hn,abs_mul,abs_of_pos (by positivity : 0<2*π*R)]
  exact (show (2:ℝ)≤2*π*R by nlinarith [Real.pi_gt_three]).trans
    (le_mul_of_one_le_left (by positivity) hu)

theorem grid_vector (j : Fin 4) : (frame hr j)∈Net (frame hr) :=
  Submodule.subset_span (mem_range_self j)

end UV.SlabPhoton.Periodic

end

/-! Measurable finite meshes of the actual cell. There is no regularity assumption on their weights and empty cells cause no singular factors. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

open Metric
open scoped Classical
variable {I : Type} {b : Frame} {ε : ℝ}

structure Partition (b : Frame) (ε : ℝ) (I : Type) where
  pt : I → V
  pick : V → I
  meas : ∀ i,MeasurableSet {x | pick x=i}
  near : ∀ x ∈ ZSpan.fundamentalDomain b,dist x (pt (pick x))≤ε

theorem finite_choice (s : Finset V) (ε : ℝ) :
    ∃ f : V → V, Measurable f ∧ (∀ x,f x ∈ insert 0 s) ∧
      ∀ x v,v∈s → dist x v<ε → dist x (f x)≤ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,measurable_const,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨f,hf,hg,h⟩ := ih
    refine ⟨fun x => if x ∈ ball a ε then a else f x,
      Measurable.ite measurableSet_ball measurable_const hf,?_,?_⟩
    · intro x
      have h' := hg x
      dsimp only
      split
      · simp
      simp only [Finset.mem_insert] at h' ⊢
      tauto
    · intro x v hv hd
      dsimp only
      split
      · exact (mem_ball.mp ‹_›).le
      next h' =>
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact False.elim (h' (mem_ball.mpr hd))
        exact h x v hv hd

theorem exists_partition (b : Frame) (he : 0<ε) :
    ∃ s : Finset V, Nonempty (Partition b ε s) := by
  classical
  have hc := (ZSpan.fundamentalDomain_isBounded b).isCompact_closure
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun x : V => ball x ε)
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self he⟩)
  obtain ⟨f,hf,hg,h⟩ := finite_choice s ε
  let pick := fun x => (⟨f x,hg x⟩ : ↥(insert 0 s))
  refine ⟨insert 0 s,⟨⟨Subtype.val,pick,?_,?_⟩⟩⟩
  · intro i
    simp only [Subtype.ext_iff,pick]
    exact hf (measurableSet_singleton _)
  · intro x hx
    obtain ⟨v,hv,hx'⟩ := mem_iUnion₂.mp (hs (subset_closure hx))
    exact h x v hv (mem_ball.mp hx')

variable (P : Partition b ε I)
def atom (i : I) := {x | P.pick x=i}
def amount (i : I) := (cellVolume b).real (atom P i)
def shifted (y x : V) := P.pick (ZSpan.fract b (x+ -y))
def sample (y : V) (i : I) := P.pt i+y

theorem atom_meas (i : I) : MeasurableSet (atom P i) := P.meas i
theorem amount_nn (i : I) : 0≤amount P i := measureReal_nonneg

theorem shifted_meas (y : V) (i : I) : MeasurableSet {x | shifted P y x=i} :=
  (roll b (-y)).measurable (P.meas i)

theorem shifted_amount (y : V) (i : I) :
    (cellVolume b).real {x | shifted P y x=i} = amount P i := by
  have h := (roll b (-y)).measure_preimage (atom_meas P i).nullMeasurableSet
  exact congrArg ENNReal.toReal h

theorem sample_near (y x : V) :
    ∃ w : Net b,dist ((w:V)+x) (sample P y (shifted P y x))≤ε := by
  refine ⟨-ZSpan.floor b (x+ -y),?_⟩
  have he := P.near _ (ZSpan.fract_mem_fundamentalDomain b (x+ -y))
  rw [show (((-ZSpan.floor b (x+ -y) : Net b):V)+x)=ZSpan.fract b (x+ -y)+y by
    rw [←select_image];abel,sample,dist_add_right]
  exact he

end UV.SlabPhoton.Periodic

end

/-! Weighted row estimates at every displacement and every positive exponential rate. The fourfold spin counting factor is retained. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

open Real UV.SlabPhoton.FiniteHop
variable {I : Type} [Fintype I] {b : Frame} {ε : ℝ} (P : Partition b ε I)

theorem quadrature (f : I → ℝ) :
    Integrable (fun x => f (P.pick x)) (cellVolume b) ∧
    (∫ x,f (P.pick x) ∂cellVolume b)=∑ i,amount P i*f i := by
  classical
  let g (i : I) := (atom P i).indicator (fun _ => f i)
  have hg (i : I) : Integrable (g i) (cellVolume b) :=
    (integrable_const _).indicator (atom_meas P i)
  have he (x) : f (P.pick x)=∑ i,g i x := by
    rw [Finset.sum_eq_single (P.pick x)]
    · exact (indicator_of_mem (show x∈atom P (P.pick x) from rfl) (fun _ => f (P.pick x))).symm
    · intro i _ hi
      exact indicator_of_notMem (show x∉atom P i from Ne.symm hi) _
    · simp
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ => hg i)]
  refine ⟨integrable_finset_sum _ (fun i _ => hg i),Finset.sum_congr rfl fun i _ => ?_⟩
  unfold g
  rw [integral_indicator (atom_meas P i),setIntegral_const,smul_eq_mul]
  rfl

theorem sum_amount : (∑ i,amount P i)=(cellVolume b).real univ := by
  simpa using (quadrature P (fun _ => 1)).2.symm

def spreadCost (s : ℝ) := Real.exp s*mass s
omit [Fintype I] in
theorem spreadCost_nn (s : ℝ) : 0≤spreadCost s :=
  mul_nonneg (Real.exp_pos _).le (mass_nonneg _)

theorem quadrature_row {s : ℝ} (hs : 0<s) (he : ε≤1) (x : V) :
    (∑ j,amount P j*exp (-s*sep b x (P.pt j)))≤spreadCost s := by
  obtain ⟨hf,hg⟩ := quadrature P (fun j => exp (-s*sep b x (P.pt j)))
  obtain ⟨hi,hh⟩ := sep_shift b hs x
  rw [←hg,spreadCost]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
  rw [←integral_const_mul]
  apply integral_mono_ae hf (hi.const_mul _)
  filter_upwards [ae_restrict_mem (ZSpan.fundamentalDomain_measurableSet b)] with y hy
  have h : sep b (P.pt (P.pick y)) y≤1 := by
    apply (sep_le b _ _ 0).trans
    rw [Submodule.coe_zero,zero_add,←dist_eq_norm]
    exact (P.near y hy).trans he
  rw [←Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sep_tri b x (P.pt (P.pick y)) y])

def mesh : Mesh (I × Fin 4) where
  r i := Real.sqrt (amount P i.1)
  d i j := sep b (P.pt i.1) (P.pt j.1)
  r0 _ := sqrt_nonneg _
  d0 _ _ := sep_pos ..
  diag _ := sep_self ..
  symm _ _ := sep_symm ..
  triangle _ _ _ := sep_tri ..

theorem mesh_total : (∑ i, (mesh P).r i^2) = 4*(cellVolume b).real univ := by
  rw [Fintype.sum_prod_type]
  simp only [mesh,Real.sq_sqrt (amount_nn ..),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←Finset.mul_sum,sum_amount]

theorem mesh_row {s : ℝ} (hs : 0<s) (he : ε≤1) :
    Row (mesh P) s (4*spreadCost s) := by
  intro i
  rw [Fintype.sum_prod_type]
  simp only [decay,mesh,Real.sq_sqrt (amount_nn ..),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (quadrature_row P hs he (P.pt i.1)) (by norm_num)

end UV.SlabPhoton.Periodic

end

/-! The periodized Wilson kernel has a jointly continuous spin entry even across the seam of the periodic cell. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open Real
variable {b : Frame} {a : ℝ} {A : V → V}

theorem lift_local (ha : 0<a) (x : V) (w : V) {D : ℝ} (hD : ‖x‖≤D) :
    liftSize a (w+x)≤peak a*exp D*fade 1 w := by
  apply (fade_major ha _).trans
  rw [mul_assoc,fade,fade,←exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (peak_nonneg _)
  have h := norm_sub_le (w+x) x
  rw [add_sub_cancel_right] at h
  linarith [norm_nonneg (w+x)]

theorem entry_continuous (hb : Spaced b) (ha : 0<a) (e : ℝ)
    (hA : Continuous A) (i j : Fin 4) :
    Continuous (fun p : V × V => endpointSpin b a e A p.1 p.2 (i,j)) := by
  let v := fun (w : Net b) (p : V × V) => (w:V)+(p.2-p.1)
  let f := fun (w : Net b) (p : V × V) => liftedEntry a e A p.1 (v w p) i j
  have h (w : Net b) : Continuous (f w) := by
    have hv : Continuous (v w) := continuous_const.add (continuous_snd.sub continuous_fst)
    apply ((chord_continuous e hA).comp (continuous_fst.prodMk hv)).mul
    simp only [spinKernel,diracSlash,Matrix.smul_apply, Matrix.sum_apply]
    unfold density wilsonHeatWindow; fun_prop
  have hu : Summable (fun w : Net b => fade 1 (w:V)) := by
    simpa only [add_zero] using (packed hb (show (0:ℝ)<1 by norm_num) 0).1
  simp_rw [entry_sum b ha]
  rw [continuous_iff_continuousAt]
  intro p
  let D := ‖p.2-p.1‖+1
  let S := {z : V × V | ‖z.2-z.1‖ < D}
  have hn : S ∈ 𝓝 p := (isOpen_lt (continuous_snd.sub continuous_fst).norm
    continuous_const).mem_nhds (show ‖p.2-p.1‖<D from lt_add_one _)
  apply ContinuousOn.continuousAt (s:=S) _ hn
  exact continuousOn_tsum (fun w => (h w).continuousOn) (hu.mul_left (peak a*exp D))
    fun w x hx => (lift_entry_le ha e A x.1 (v w x) i j).trans
      (lift_local ha (x.2-x.1) (w:V) (le_of_lt hx))

theorem cell_rebase (hp : LatticePeriodic b A) (ha : 0<a) (e : ℝ)
    (x y : V) (u v : Net b) (i j : Fin 4) :
    endpointSpin b a e A ((u:V)+x) ((v:V)+y) (i,j) =
    endpointSpin b a e A x y (i,j) := by
  rw [entry_sum b ha,entry_sum b ha]
  apply Eq.trans _ ((Equiv.addRight (v-u)).tsum_eq
    (fun w : Net b => liftedEntry a e A x ((w:V)+(y-x)) i j))
  apply tsum_congr
  intro w
  change _ = liftedEntry a e A x (((w+(v-u):Net b):V)+(y-x)) i j
  rw [Submodule.coe_add,Submodule.coe_sub,
    show (w:V)+(v+y-(u+x))=(w:V)+(v-u : V)+(y-x) by abel]
  have he (z : V) : chordPhase e A (u+x) z=chordPhase e A x z := by
    unfold chordPhase
    simp_rw [add_assoc (u:V) x,hp u]
  rw [liftedEntry,he]
  rfl

end UV.SlabPhoton.Periodic

end

/-! Compactness of one cell gives a common modulus for simultaneous endpoint approximation, including arbitrary common translations of the mesh. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


variable {b : Frame} {a : ℝ} {A : V → V}

theorem uniform_entry (hb : Spaced b) (ha : 0<a) (e : ℝ)
    (hA : Continuous A) (hp : LatticePeriodic b A) (i j : Fin 4) :
    UniformContinuous (fun p : V × V => endpointSpin b a e A p.1 p.2 (i,j)) := by
  rw [Metric.uniformContinuous_iff]
  intro c hc
  let f := fun p : V × V => endpointSpin b a e A p.1 p.2 (i,j)
  have hk := (ZSpan.fundamentalDomain_isBounded b).isCompact_closure
  obtain ⟨δ,hd,h⟩ := Metric.mem_uniformity_dist.mp
    ((hk.prod hk).uniformContinuousAt_of_continuousAt f
      (fun _ _ => (entry_continuous hb ha e hA i j).continuousAt) (Metric.dist_mem_uniformity hc))
  refine ⟨δ,hd,?_⟩
  rintro ⟨x,y⟩ ⟨x',y'⟩ hxy
  let u := -ZSpan.floor b x
  let v := -ZSpan.floor b y
  have hl : dist ((u:V)+x,(v:V)+y) ((u:V)+x',(v:V)+y')<δ := by
    simpa only [Prod.dist_eq,dist_add_left] using hxy
  have hx : (u:V)+x∈closure (ZSpan.fundamentalDomain b) :=
    subset_closure ((cell_hit b x u).mpr rfl)
  have hy : (v:V)+y∈closure (ZSpan.fundamentalDomain b) :=
    subset_closure ((cell_hit b y v).mpr rfl)
  have ht : dist (f ((u:V)+x,(v:V)+y)) (f ((u:V)+x',(v:V)+y')) < c := h hl ⟨hx,hy⟩
  simpa only [f,cell_rebase hp ha e] using ht

end UV.SlabPhoton.Periodic

end

/-! Finite measurable cells on the physical measure. No lower bound on the cell masses is needed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Cells

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedFredholm UV.BoundedHop
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate


variable {X I : Type} [MeasurableSpace X]

structure Labelling (X I : Type) [MeasurableSpace X] where
  site : X → I
  measurable : ∀ i, MeasurableSet {x | site x = i}

variable (μ : Measure X) [IsFiniteMeasure μ] (q : Labelling X I)
def sensor (i : I) : Lp ℂ 2 μ :=
  indicatorConstLp 2 (q.measurable i) (measure_ne_top μ _) (1:ℂ)

def weight (i : I) := μ.real {x | q.site x=i}

theorem sensor_read (i : I) (f : Lp ℂ 2 μ) :
    ⟪sensor μ q i,f⟫ = ∫ x in {x | q.site x=i},f x ∂μ := by
  rw [sensor,L2.inner_indicatorConstLp_one]

omit [IsFiniteMeasure μ] in
theorem finite_coe (v : I → Lp ℂ 2 μ) (s : Finset I) :
    ∀ᵐ x ∂μ,(∑ i∈s, v i : Lp ℂ 2 μ) x = ∑ i∈s,v i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact Lp.coeFn_zero ℂ 2 μ
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (v a) (∑ i∈s,v i),ih] with x hx hi
    rw [hx,Pi.add_apply,hi]

variable [Fintype I]
def packet (z : I → ℂ) : Lp ℂ 2 μ := ∑ i,z i • sensor μ q i

theorem packet_coe (z : I → ℂ) : ∀ᵐ x ∂μ,packet μ q z x=z (q.site x) := by
  classical
  have hs (i : I) : ∀ᵐ x ∂μ, (z i • sensor μ q i : Lp ℂ 2 μ) x =
      if q.site x=i then z i else 0 := by
    have h : ⇑(sensor μ q i) =ᵐ[μ] {x | q.site x=i}.indicator (fun _ => (1:ℂ)) :=
      indicatorConstLp_coeFn
    filter_upwards [h,Lp.coeFn_smul (z i) (sensor μ q i)] with x hx hy
    rw [hy,Pi.smul_apply,hx,smul_eq_mul]
    by_cases he : q.site x=i <;> simp [indicator,he]
  filter_upwards [finite_coe μ (fun i => z i • sensor μ q i) Finset.univ,
    ae_all_iff.mpr hs] with x hx h
  unfold packet
  rw [hx]
  simp only [h,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem packet_read (z : I → ℂ) (i : I) :
    ⟪sensor μ q i,packet μ q z⟫ = (weight μ q i:ℂ) * z i := by
  rw [sensor_read]
  have h : (∫ x in {x | q.site x=i},packet μ q z x ∂μ) =
      ∫ _ in {x | q.site x=i},z i ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (packet_coe μ q z),ae_restrict_mem (q.measurable i)]
      with x hx hi
    rw [hx,show q.site x=i from hi]
  rw [h,setIntegral_const,Complex.real_smul,weight]

end UV.SlabPhoton.Cells

end

/-! A measurable kernel obtained by sampling any bounded matrix on a finite labelling. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Cells

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedFredholm UV.BoundedHop
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate


variable {X I : Type} [MeasurableSpace X] [Fintype I] (q : Labelling X I)
    (M : Matrix I I ℂ)

theorem read_measurable :
    Measurable (fun p : X × X => M (q.site p.1) (q.site p.2)) := by
  intro S _
  have h : (fun p : X × X => M (q.site p.1) (q.site p.2)) ⁻¹' S =
      ⋃ k ∈ {k : I × I | M k.1 k.2 ∈ S},
        {x | q.site x=k.1} ×ˢ {x | q.site x=k.2} := by
    ext p
    constructor
    · intro hp
      exact mem_iUnion₂.mpr ⟨(q.site p.1,q.site p.2),hp,rfl,rfl⟩
    · intro hp
      obtain ⟨k,hk,hi,hj⟩ := mem_iUnion₂.mp hp
      change M (q.site p.1) (q.site p.2) ∈ S
      rw [show q.site p.1=k.1 from hi,show q.site p.2=k.2 from hj]
      exact hk
  rw [h]
  exact MeasurableSet.biUnion (Set.to_countable _) fun k _ =>
    (q.measurable k.1).prod (q.measurable k.2)

def sampled {C : ℝ} (hc : 0≤C) (h : ∀ i j,‖M i j‖≤C) : SlabKernel.Bounded X where
  val x y := M (q.site x) (q.site y)
  measurable := read_measurable q M
  bound := C
  nonneg := hc
  bounded _ _ := h _ _

end UV.SlabPhoton.Cells

end

/-! The row of a finite-valued spin kernel is an actual L² packet. The resulting finite rank decomposition is an identity of continuous operators. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Cells

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedFredholm UV.BoundedHop
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate


variable {X I : Type} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) [IsFiniteMeasure μ] (q : Labelling X I)

theorem row_read (K : SlabKernel.Bounded X) (M : Matrix I I ℂ)
    (hv : ∀ x y,K.val x y=M (q.site x) (q.site y)) (x : X) :
    SlabKernel.row μ K x = packet μ q (fun j => conj (M (q.site x) j)) := by
  apply Lp.ext
  filter_upwards [SlabKernel.row_coe μ K x,packet_coe μ q (fun j => conj (M (q.site x) j))]
    with y hy he
  rw [hy,he,hv]

theorem row_integral (K : SlabKernel.Bounded X) (M : Matrix I I ℂ)
    (hv : ∀ x y,K.val x y=M (q.site x) (q.site y)) (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ,SlabKernel.operator μ K f x =
      ∑ j,M (q.site x) j*⟪sensor μ q j,f⟫ := by
  filter_upwards [SlabKernel.operator_pair_ae μ K f] with x hx
  rw [hx,row_read μ q K M hv,packet,sum_inner]
  simp only [inner_smul_left,starRingEnd_apply,star_star]

def column (M : Matrix I I ℂ) (m : ℝ) (j : I) :=
  packet μ q (fun i => -((m:ℂ)⁻¹*M i j))

theorem step_action (K : SlabKernel.Bounded X) (M : Matrix I I ℂ)
    (hv : ∀ x y,K.val x y=M (q.site x) (q.site y)) (m : ℝ) (f : Lp ℂ 2 μ) :
    nuclearOperator (sensor μ q) (column μ q M m) f =
      (-((m:ℂ)⁻¹)) • SlabKernel.operator μ K f := by
  let h := fun j => ⟪sensor μ q j,f⟫
  let v : I → Lp ℂ 2 μ := fun j => h j • column μ q M m j
  have he : nuclearOperator (sensor μ q) (column μ q M m) f = ∑ j,v j := by
    simp only [nuclearOperator,tsum_fintype,ContinuousLinearMap.sum_apply,
      nuclear_rank_one_apply,v,h]
  rw [he]
  apply Lp.ext
  have hy (j : I) : ∀ᵐ x ∂μ, v j x=h j*(-((m:ℂ)⁻¹*M (q.site x) j)) := by
    filter_upwards [Lp.coeFn_smul (h j) (column μ q M m j),
      packet_coe μ q (fun i => -((m:ℂ)⁻¹*M i j))] with x hx hk
    unfold v
    rw [hx,Pi.smul_apply,smul_eq_mul,column,hk]
  filter_upwards [finite_coe μ v Finset.univ,ae_all_iff.mpr hy,
    Lp.coeFn_smul (-(m:ℂ)⁻¹) (SlabKernel.operator μ K f),row_integral μ q K M hv f]
    with x hx hj hs hr
  rw [hx,hs,Pi.smul_apply,smul_eq_mul,hr,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hj];unfold h;ring

end UV.SlabPhoton.Cells

end

/-! Sylvester's identity converts arbitrary cell masses, including zero, into symmetric square-root weights without an inverse. Vanishing chiral diagonal restores the ordinary determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Cells

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedFredholm UV.BoundedHop
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate


open Matrix UV.WilsonCharge UV.CellSpectrum
variable {X I J : Type} [MeasurableSpace X] [Fintype I] [DecidableEq I]
    (μ : Measure X) [IsFiniteMeasure μ] (q : Labelling X I)
    (M : Matrix I I ℂ) (m : ℝ) (r : I → ℝ)

def weightedData : Matrix I I ℂ :=
  Matrix.of fun i j => (r i:ℂ)*(r j:ℂ)*(m:ℂ)⁻¹*M i j

theorem determinant_mass (hr : ∀ i,r i^2=weight μ q i) :
    schurNuclearDet (sensor μ q) (column μ q M m) =
      (1+weightedData M m r).det := by
  let C := diagonal (fun i => (r i:ℂ))
  let B := Matrix.of (fun i j => (r i:ℂ)*(m:ℂ)⁻¹*M i j)
  have h : weightedData M m r=B*C := by
    ext i j
    simp only [B,C,weightedData,of_apply,mul_diagonal]
    ring
  rw [h,det_one_add_mul_comm,schur_det_principal_minors,schurNuclearDet,tsum_fintype]
  apply Finset.sum_congr rfl
  intro s _
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.submatrix_apply,column,packet_read,C,B,diagonal_mul,of_apply,←hr,
    Complex.ofReal_pow]
  ring

variable [DecidableEq J] (d : HilbertBasis J ℂ (Lp ℂ 2 μ))
def traceData (K : SlabKernel.Bounded X) : TraceKernel J :=
  (0,(m:ℂ)⁻¹ • table μ d K)

omit [DecidableEq J] in
theorem trace_entry (K : SlabKernel.Bounded X) (i j : J) :
    matrixEntry (traceData μ m d K).2 i j =
      (m:ℂ)⁻¹ * ⟪d i,SlabKernel.operator μ K (d j)⟫ := rfl

theorem determinant_step (hr : ∀ i,r i^2=weight μ q i)
    (K : SlabKernel.Bounded X) (hv : ∀ x y,K.val x y=M (q.site x) (q.site y))
    (hd : ∀ i,⟪d i,SlabKernel.operator μ K (d i)⟫ = 0) :
    restoredHS (traceData μ m d K) = (1+weightedData M m r).det := by
  rw [←determinant_mass μ q M m r hr]
  apply det_table_eq d _ _ (summable_of_finite_support (Set.toFinite _)) _ rfl
  · intro i j
    rw [trace_entry,step_action μ q K M hv,inner_smul_right,neg_mul,neg_neg]
  intro i
  rw [trace_entry,hd,mul_zero]

end UV.SlabPhoton.Cells

end

/-! Uniform kernel error on a fixed torus controls the entire infinite Hilbert matrix. No uniformity of this continuity estimate in the period is needed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Cells

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedFredholm UV.BoundedHop
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate


open UV.WilsonCharge
variable {X J : Type} [MeasurableSpace X] [Countable J]
    (μ : Measure X) [IsFiniteMeasure μ] (m : ℝ) (d : HilbertBasis J ℂ (Lp ℂ 2 μ))

theorem operator_table_close (K L : SlabKernel.Bounded X)
    {c : ℝ} (hc : 0≤c) (h : ∀ x y,‖K.val x y-L.val x y‖≤c) :
    dist (table μ d K) (table μ d L) ≤ c * μ.real univ := by
  let E : SlabKernel.Bounded X := {
    val := fun x y => K.val x y-L.val x y
    measurable := K.measurable.sub L.measurable
    bound := c
    nonneg := hc
    bounded := h }
  have he := table_difference μ d E K L L 0 (fun x y => by
    simp only [E,zero_smul,sub_zero])
  rw [zero_smul,sub_zero] at he
  rw [dist_eq_norm,← he]
  exact table_bound μ d E

theorem table_limit {α : Type} {l : Filter α}
    (K : α → SlabKernel.Bounded X) (L : SlabKernel.Bounded X)
    (h : ∀ c : ℝ, 0<c → ∀ᶠ t in l,∀ x y,‖(K t).val x y-L.val x y‖≤c) :
    Tendsto (fun t => table μ d (K t)) l (𝓝 (table μ d L)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let c := ε/(1+μ.real univ)
  have hp : 0 < c := by unfold c;positivity
  filter_upwards [h c hp] with t ht
  apply (operator_table_close μ d (K t) L hp.le ht).trans_lt
  have hh : c*(1+μ.real univ)=ε := div_mul_cancel₀ _ (by positivity)
  linarith

theorem restored_limit [DecidableEq J] {α : Type} {l : Filter α}
    (K : α → SlabKernel.Bounded X) (L : SlabKernel.Bounded X)
    (h : ∀ c : ℝ, 0<c → ∀ᶠ t in l,∀ x y,‖(K t).val x y-L.val x y‖≤c) :
    Tendsto (fun t => restoredHS (traceData μ m d (K t))) l (𝓝 (restoredHS (traceData μ m d L))) := by
  simp only [restoredHS,traceData,Complex.exp_zero,one_mul]
  exact (hs_det_continuous.tendsto _).comp ((table_limit μ d K L h).const_smul _)

end UV.SlabPhoton.Cells

end

/-! Lifting the position cells to the four physical spin coordinates preserves each spatial mass exactly. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open Cells
variable {I : Type} {b : Frame} {ε a : ℝ} (P : Partition b ε I)
    (y : V) (ha : 0<a) (e : ℝ) (A : V → V)
def sites : Labelling SpinPoint (I × Fin 4) where
  site p := (shifted P y p.1,p.2)
  measurable k := by
    simp only [Prod.ext_iff]
    exact (shifted_meas P y k.1).prod (measurableSet_singleton k.2)

theorem site_mass (i : I × Fin 4) :
    (mesh P).r i ^2 = weight (spinVolume b) (sites P y) i := by
  have he : {x | (sites P y).site x=i} =
      {u | shifted P y u=i.1} ×ˢ ({i.2} : Set (Fin 4)) := by
    ext p
    simp [sites,Prod.ext_iff]
  rw [weight,he,spinVolume,measureReal_prod_prod,shifted_amount]
  simp [mesh,measureReal_def,amount]

def data (a : ℝ) : Matrix (I × Fin 4) (I × Fin 4) ℂ :=
  Matrix.of fun i j => endpointSpin b a e A (sample P y i.1) (sample P y j.1) (i.2,j.2)
def model (a m : ℝ) := weightedData (data P y e A a) m (mesh P).r

variable [Fintype I]
def step : SlabKernel.Bounded SpinPoint :=
  sampled (sites P y) (data P y e A a) (endpoint_entry_bound b ha).choose_spec.1
    (fun i j => (endpoint_entry_bound b ha).choose_spec.2 e A _ _ i.2 j.2)

theorem step_value (x z : SpinPoint) :
    (step P y ha e A).val x z = endpointSpin b a e A
      (sample P y (shifted P y x.1)) (sample P y (shifted P y z.1)) (x.2,z.2) := rfl

end UV.SlabPhoton.Periodic

end

/-! Smooth periodic backgrounds use the same slab determinant and massive hopping as the source. The finite-volume weight is uniformly bounded for all real backgrounds. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.RelativeSoft UV.HeatLinkDeterminant UV.CellSpectrum UV.BoundedHop
open scoped ContDiff
structure Connection (b : Frame) extends UV.BoundedHop.Field where
  smooth : ContDiff ℝ ∞ A
  periodic : LatticePeriodic b A

variable {b : Frame} {a : ℝ} (ha : 0<a) (e m : ℝ)
def position (b : Frame) := ChordFrame.ofBasis b
def weightAt (F : Connection b) := scalarDet (position b) ha F.toField m e
def logAt (F : Connection b) := Real.log (weightAt ha e m F)
def maxWeight (b : Frame) := Real.exp ((‖(m:ℂ)⁻¹‖ * (endpoint_entry_bound b ha).choose *
  (chiralVolume b).real univ)^2)

theorem weight_interval (F : Connection b) :
    1 ≤ weightAt ha e m F ∧ weightAt ha e m F ≤ maxWeight ha m b := by
  let K := chiralKernel false b ha e m F.ha
  let d := spinBasis (position b) 2
  let v := fun i => SlabKernel.operator (chiralVolume b) K (d i)
  have hs := SlabKernel.operator_square_columns (chiralVolume b) K d
  obtain ⟨_,hl,hu⟩ := chiral_vacuum_bounds v hs
  refine ⟨hl,hu.trans (Real.exp_le_exp.mpr ?_)⟩
  have h := table_bound (chiralVolume b) d K
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [table_sq] at h'
  exact h'

theorem weight_pos (F : Connection b) : 0<weightAt ha e m F :=
  lt_of_lt_of_le zero_lt_one (weight_interval ha e m F).1

theorem exact_weight (F : Connection b) :
    (weightAt ha e m F:ℂ) = UV.WilsonCharge.restoredHS
      (jetTable b ha F.toField (blockBasis (position b)) m 0 e) :=
  scalarDet_eq (position b) ha F.toField m F.smooth F.periodic e

end UV.SlabPhoton.Periodic

end

/-! The actual periodic kernel has zero diagonal in every spin basis column on every shifted mesh. All spin slots and winding images are retained. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.CellSpectrum UV.FurtherCurvatureShell Cells UV.WilsonCharge UV.BoundedHop
open scoped ComplexInnerProductSpace
variable {I : Type} [Fintype I] {b : Frame} {ε a : ℝ} (P : Partition b ε I)
    (y : V) (ha : 0<a) (e m : ℝ) (F : Connection b)

theorem step_same (p q : V) (i : Fin 4) : (step P y ha e F.A).val (p,i) (q,i) = 0 := by
  rw [step_value]
  have he : ∀ i, ∃ u j,spinSlot u j=i := by decide
  obtain ⟨u,j,rfl⟩ := he i
  exact endpoint_same b ha e F.A _ _ u j j

theorem step_zero (k : HalfIndex ⊕ HalfIndex) :
    inner ℂ (blockBasis (position b) k) (SlabKernel.operator (spinVolume b)
      (step P y ha e F.A) (blockBasis (position b) k))=0 := by
  let D := position b
  let i := (blockOrder k).1
  let L := scalarKernel D ha e F.ha i i
  have hh (p q : V) : (step P y ha e F.A).val (p,i) (q,i) = (0:ℂ) * L.val p q := by
    rw [zero_mul,step_same]
  rw [block_vector,spinVector,inject_inner]
  have he := component D _ L i i 0 hh (cellBasis D (blockOrder k).2)
  rw [zero_smul] at he
  exact (congrArg (fun v => inner ℂ (cellBasis D (blockOrder k).2) v) he).trans (inner_zero_right _)

theorem step_det [DecidableEq I] :
    restoredHS (traceData (spinVolume b) m (blockBasis (position b)) (step P y ha e F.A)) =
    (1+model P y e F.A a m).det :=
  determinant_step (spinVolume b) (sites P y) (data P y e F.A a) m (mesh P).r
    (blockBasis (position b)) (site_mass P y) (step P y ha e F.A) (fun _ _ => rfl)
    (step_zero P y ha e F)

end UV.SlabPhoton.Periodic

end

/-! At every fixed period the normalized finite determinant tends to the ordinary source determinant. The mesh shift may change with the direction, background and mesh. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.CellSpectrum UV.BoundedHop UV.WilsonCharge FiniteHop Cells
variable {b : Frame} {a : ℝ} (hb : Spaced b) (ha : 0<a)
    (e m : ℝ) (F : Connection b)
    {I : ℕ → Type} [∀ n,Fintype (I n)] {ε : ℕ → ℝ}
    (P : ∀ n,Partition b (ε n) (I n)) (hε : Tendsto ε atTop (𝓝 0))
    (y : ℕ → V)

include hb hε
theorem recover_kernel (c : ℝ) (hc : 0<c) :
    ∀ᶠ n in atTop, ∀ x z,‖(step (P n) (y n) ha e F.A).val x z -
      (UV.BoundedHop.kernel b ha F.toField 0 e).val x z‖≤c := by
  have h (i j : Fin 4) : ∀ᶠ n in atTop,∀ p q : V × V,dist p q ≤ ε n →
      dist (endpointSpin b a e F.A p.1 p.2 (i,j))
        (endpointSpin b a e F.A q.1 q.2 (i,j)) < c := by
    obtain ⟨δ,hd,hh⟩ := Metric.uniformContinuous_iff.mp
      (uniform_entry hb ha e F.ha F.periodic i j) c hc
    filter_upwards [hε.eventually (gt_mem_nhds hd)] with n hn
    exact fun p q hp => hh (hp.trans_lt hn)
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (h i))] with n hn
  intro x z
  obtain ⟨u,hu⟩ := sample_near (P n) (y n) x.1
  obtain ⟨v,hv⟩ := sample_near (P n) (y n) z.1
  have H := hn x.2 z.2 ((u:V)+x.1,(v:V)+z.1)
    (sample (P n) (y n) (shifted (P n) (y n) x.1),sample (P n) (y n) (shifted (P n) (y n) z.1))
    (show max _ _ ≤ ε n from max_le hu hv)
  dsimp only at H
  rw [cell_rebase F.periodic ha e,dist_comm,dist_eq_norm] at H
  rw [step_value]
  simp only [UV.BoundedHop.kernel,entry_zero b ha]
  exact H.le

variable [∀ n,DecidableEq (I n)]

theorem recover_det :
    Tendsto (fun n => (1+model (P n) (y n) e F.A a m).det)
      atTop (𝓝 (weightAt ha e m F:ℂ)) := by
  simp_rw [←step_det _ _ ha e m F,exact_weight ha e m F]
  exact restored_limit (spinVolume b) m (blockBasis (position b)) _ _
    (recover_kernel hb ha e F P hε y)

theorem recover_log :
    Tendsto (fun n => radial (model (P n) (y n) e F.A a m) 1)
      atTop (𝓝 (logAt ha e m F)) := by
  have h := (recover_det hb ha e m F P hε y).norm
  rw [Complex.norm_real,Real.norm_of_nonneg (weight_pos ha e m F).le] at h
  simpa only [radial,compressedPencil,Complex.ofReal_one,one_smul,logAt] using
    h.log (weight_pos ha e m F).ne'

end UV.SlabPhoton.Periodic

end

/-! All matrix envelopes and exponents depend on the width and mass alone. The Wilson phase has norm one at every real charge. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open Cells FiniteHop
open scoped ComplexConjugate
variable {I : Type} {b : Frame} {ε a m : ℝ} (P : Partition b ε I)
    (y : V) (ha : 0<a) (e : ℝ) (hm : 0<m) (F : Connection b)
def chooseRates (a : ℝ) (hm : 0<m) : Rates := by
  let t := pixels a/m
  let K := 4*spreadCost 1
  have ht : 0≤t := div_nonneg (pixels_nonneg _) hm.le
  have hk : 0≤K := mul_nonneg (by norm_num) (spreadCost_nn _)
  have h := exists_rate ht hk
  exact ⟨t,K,scaleRate t K,4*spreadCost (scaleRate t K/2),ht,hk,h.1,h.2.1,h.2.2,
    mul_nonneg (by norm_num) (spreadCost_nn _)⟩

def factor (m : ℝ) (i j : I × Fin 4) := (mesh P).r i*(mesh P).r j/m
include hm in
theorem factor_pos (i j : I × Fin 4) : 0≤factor P m i j :=
  div_nonneg (mul_nonneg ((mesh P).r0 _) ((mesh P).r0 _)) hm.le

theorem model_entry (m : ℝ) (i j : I × Fin 4) :
    model P y e F.A a m i j = (factor P m i j:ℂ)* endpointSpin b a e F.A
      (sample P y i.1) (sample P y j.1) (i.2,j.2) := by
  simp only [model,weightedData,data,Matrix.of_apply,factor,Complex.ofReal_inv,
    Complex.ofReal_mul,div_eq_mul_inv]

include ha
theorem weighted_lifts (hb : Spaced b) (i j : I × Fin 4) :
    factor P m i j * (∑' w : Net b,liftSize a (path (P.pt i.1) (P.pt j.1) w)) ≤
      bare (chooseRates a hm) (mesh P) i j := by
  apply (mul_le_mul_of_nonneg_left (folded hb ha _ _) (factor_pos P hm i j)).trans_eq
  change _ = pixels a / m * ((mesh P).r i*(mesh P).r j*Real.exp (-3*sep b (P.pt i.1) (P.pt j.1)))
  unfold factor
  ring

theorem sized (hb : Spaced b) :
    Sized (chooseRates a hm) (mesh P) (model P y e F.A a m) := by
  constructor
  · intro i j
    rw [model_entry P y e F,model_entry P y e F,map_mul,Complex.conj_ofReal,
      endpoint_skew F.periodic ha,factor,factor,mul_comm ((mesh P).r j),mul_neg]
  intro i j
  rw [model_entry P y e F,norm_mul,Complex.norm_real,Real.norm_of_nonneg (factor_pos P hm i j)]
  apply le_trans _ (weighted_lifts P ha hm hb i j)
  apply mul_le_mul_of_nonneg_left _ (factor_pos P hm i j)
  rw [entry_sum b ha,sample,sample,add_sub_add_right_eq_sub]
  have hh := lift_sum b ha (P.pt j.1-P.pt i.1)
  have hs := hh.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun w : Net b => lift_entry_le ha e F.A (P.pt i.1+y) (path (P.pt i.1) (P.pt j.1) w) i.2 j.2)
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun _ => lift_entry_le ha ..) hh)

end UV.SlabPhoton.Periodic

end

/-! The root gauge is a smooth periodic replacement for a linear primitive. It removes constant slopes locally while respecting the holonomy of winding links. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open Real
variable {R : ℝ} (hr : 0<R)

theorem cos_distance (x : ℝ) : |cos x-1| ≤ |x| := by
  have h (t : ℝ) : HasDerivAt (fun u => cos (u*x)) (-sin (t*x)*(1*x)) t :=
    ((hasDerivAt_id' t).mul_const x).cos
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f:=fun t => cos (t*x)) (f':=fun t => -sin (t*x)*(1*x))
    (C:=|x|) (fun t _ => (h t).hasDerivWithinAt)
    (fun t _ => by
      rw [Real.norm_eq_abs,abs_mul,abs_neg,one_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))
  simpa only [zero_mul,one_mul,cos_zero,Real.norm_eq_abs] using hh

include hr
theorem component_price (d z : ℝ) :
    |z-(R*sin ((d+z)/R)-R*sin (d/R))| ≤ |z| *((|d|+|z|)/R) := by
  let f := fun t : ℝ => t*z-R*sin ((d+t*z)/R)
  let g := fun t : ℝ => z*(1-cos ((d+t*z)/R))
  have h (t : ℝ) : HasDerivAt f (g t) t := by
    have ht := (hasDerivAt_id' t).mul_const z
    have he := ht.sub ((((ht.const_add d).div_const R).sin).const_mul R)
    convert he using 1
    unfold g
    field_simp
  have hh : ‖f 1-f 0‖ ≤ |z| *((|d|+|z|)/R) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f':=g) (fun t _ => (h t).hasDerivWithinAt) ?_
    intro t ht
    unfold g
    rw [Real.norm_eq_abs,abs_mul,abs_sub_comm]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (cos_distance _).trans
    rw [abs_div,abs_of_pos hr]
    apply div_le_div_of_nonneg_right _ hr.le
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg ht.1]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) ht.2.le)
  rw [Real.norm_eq_abs] at hh
  convert hh using 2
  unfold f
  ring_nf

end UV.SlabPhoton.Periodic

end

/-! Spatial residual of the periodic primitive with component periods 2πR. The price is proportional to the true distance from the anchor and the lifted link length. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open Real
variable {R : ℝ} (hr : 0<R)
def arm (R : ℝ) (x : V) : V := WithLp.toLp 2 (fun j => R*sin (x j/R))
def miss (R : ℝ) (x z : V) := z-(arm R (x+z)-arm R x)

include hr
theorem arm_period (w : Net (frame hr)) (x : V) : arm R ((w:V)+x)=arm R x := by
  ext j
  obtain ⟨n,hn⟩ := grid hr w j
  change R*sin (((w:V)+x) j/R)=R*sin (x j/R)
  rw [PiLp.add_apply,hn,
    show ((n:ℝ)*(2*π*R)+x j)/R=x j/R+n*(2*π) by field_simp;ring,
    sin_add_int_mul_two_pi]

theorem miss_norm (x z : V) : ‖miss R x z‖≤‖z‖*((‖x‖+‖z‖)/R) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have h : ‖miss R x z j‖ ≤ ‖z j‖*((‖x j‖+‖z j‖)/R) :=
    component_price hr (x j) (z j)
  exact h.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add (PiLp.norm_apply_le x j) (PiLp.norm_apply_le z j)) hr.le) (norm_nonneg _))

end UV.SlabPhoton.Periodic

end

/-! A direct L² estimate for line sampling. The averaging law has total mass one and the second moment comparison is proved before exchanging the integrals. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


def segmentLaw : Measure ℝ := volume.restrict (Ioc 0 1)
instance : IsProbabilityMeasure segmentLaw := by
  constructor
  simp [segmentLaw,Real.volume_Ioc]

theorem segment_one : segmentLaw.real univ=1 := by simp [measureReal_def]

theorem bounded_int {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {f : Y → ℝ} (hf : AEStronglyMeasurable f μ) {B : ℝ} (h : ∀ y, |f y|≤B) :
    Integrable f μ :=
  (integrable_const B).mono' hf (ae_of_all _ fun y => (Real.norm_eq_abs _).le.trans (h y))

theorem average_square {f : ℝ → ℝ} (hf : Integrable f segmentLaw)
    (hg : Integrable (fun t => f t^2) segmentLaw) :
    (∫ t,f t ∂segmentLaw)^2≤∫ t,f t^2 ∂segmentLaw := by
  let c := ∫ t,f t ∂segmentLaw
  have h := integral_mono ((hf.const_mul (2*c)).sub (integrable_const (c^2))) hg
    (show (fun t => 2*c*f t)-(fun _ => c^2) ≤ fun t => f t^2 from
      fun t => by simp only [Pi.sub_apply];nlinarith [sq_nonneg (c-f t)])
  simp only [Pi.sub_def,integral_sub (hf.const_mul _) (integrable_const _),
    integral_const_mul,integral_const,segment_one,one_smul] at h
  change 2*c*c-c^2 ≤ _ at h
  exact le_trans (show c^2≤2*c*c-c^2 by linarith) h

theorem segment_bound {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (f : Y → ℝ → ℝ) (hm : Measurable (Function.uncurry f))
    {B C : ℝ} (hb : ∀ y t, |f y t|≤B)
    (hc : ∀ t ∈ Ioc (0:ℝ) 1,(∫ y,f y t^2 ∂μ)≤C) :
    Integrable (fun y => (∫ t,f y t ∂segmentLaw)^2) μ ∧
      (∫ y,(∫ t,f y t ∂segmentLaw)^2 ∂μ)≤C := by
  have h (y t) : |f y t^2|≤B^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb y t) _
  have hi : Integrable (Function.uncurry (fun y t => f y t^2)) (μ.prod segmentLaw) :=
    bounded_int _ (hm.pow_const 2).aestronglyMeasurable (fun p => h p.1 p.2)
  have hj (y) : (∫ t,f y t ∂segmentLaw)^2 ≤ ∫ t,f y t^2 ∂segmentLaw := by
    have hx : Measurable (f y) := hm.comp (measurable_const.prodMk measurable_id)
    exact average_square (bounded_int _ hx.aestronglyMeasurable (hb y))
      (bounded_int _ (hx.pow_const 2).aestronglyMeasurable (h y))
  have hp : Integrable (fun y => (∫ t,f y t ∂segmentLaw)^2) μ :=
    hi.integral_prod_left.mono'
      (hm.stronglyMeasurable.integral_prod_right'.measurable.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun y => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (hj y))
  refine ⟨hp,(integral_mono hp hi.integral_prod_left hj).trans ?_⟩
  change (∫ y, ∫ t,f y t^2 ∂segmentLaw ∂μ)≤C
  rw [integral_integral_swap hi]
  apply le_trans (integral_mono_ae hi.integral_prod_right (integrable_const C)
    ((ae_restrict_mem measurableSet_Ioc).mono hc))
  rw [integral_const,segment_one,one_smul]

end UV.SlabPhoton.Periodic

end

/-! Real slab directions are controlled in the physical L² measure. Translation of the fundamental cell does not change either quadratic bound. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


variable {R : ℝ} {hr : 0<R} {b : Frame} {U : ℝ}

theorem invariant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : V → E) (hf : Continuous f)
    (hp : ∀ w : Net b,∀ x : V, f ((w:V)+x)=f x) (d : V) :
    (∫ x,f (x+d) ∂cellVolume b) = ∫ x,f x ∂cellVolume b := by
  have h (x : V) : f (ZSpan.fract b (x+d))=f (x+d) := by
    rw [←select_image,hp]
  simp_rw [← h]
  rw [←integral_map (roll b d).measurable.aemeasurable hf.aestronglyMeasurable,
    (roll b d).map_eq]

def diff (B : V → V) (x d : V) := B (x+d)-B x
structure Controlled (B : Connection (frame hr)) (U : ℝ) : Prop where
  nonneg : 0≤U
  base : (∫ x,‖B.A x‖^2 ∂cellVolume (frame hr))≤R^2*U
  move : ∀ d,(∫ x,‖diff B.A x d‖^2 ∂cellVolume (frame hr))≤‖d‖^2*U

variable {B : Connection (frame hr)} (hB : Controlled B U)

theorem diff_bound (F : Connection b) (x d : V) : ‖diff F.A x d‖≤2*F.M :=
  (norm_sub_le ..).trans ((add_le_add (F.hb _) (F.hb _)).trans_eq (two_mul _).symm)

theorem base_int (F : Connection b) (d : V) :
    Integrable (fun x => ‖F.A (x+d)‖^2) (cellVolume b) := by
  apply bounded_int _ ((F.ha.comp (continuous_id.add continuous_const)).norm.pow 2).aestronglyMeasurable
    (B:=F.M^2)
  intro x
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (F.hb _) _

theorem diff_int (F : Connection b) (o d : V) :
    Integrable (fun x => ‖diff F.A (x+o) d‖^2) (cellVolume b) := by
  have hc := F.ha
  refine bounded_int _ (B:=(2*F.M)^2) (by unfold diff;fun_prop) ?_
  intro x
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (diff_bound ..) _

include hB

theorem control_at (o : V) : (∫ x,‖B.A (x+o)‖^2 ∂cellVolume (frame hr)) ≤ R^2*U :=
  le_trans (invariant (b:=frame hr) (fun x => ‖B.A x‖^2) (B.ha.norm.pow _)
    (fun w x => by simp only [B.periodic w]) o).le hB.base

theorem control_diff (o d : V) :
    (∫ x,‖diff B.A (x+o) d‖^2 ∂cellVolume (frame hr)) ≤ ‖d‖^2*U := by
  have hc := B.ha
  apply le_trans _ (hB.move d)
  exact (invariant (b:=frame hr) (fun x => ‖diff B.A x d‖^2) (by unfold diff;fun_prop)
    (fun w x => by simp only [diff,add_assoc (w:V) x,B.periodic w]) o).le

end UV.SlabPhoton.Periodic

end

/-! The real sampled line after subtracting the field at its root. The displacement to the beginning of the link can be any periodic representative. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


variable {R : ℝ} {hr : 0<R} {b : Frame} {U : ℝ}

def slope (B : V → V) (o d z y : V) (t : ℝ) := ⟪z,diff B (y+o) (d+t • z)⟫
def residual (B : V → V) (o d z y : V) := ∫ t,slope B o d z y t ∂segmentLaw

theorem slope_cont (F : Connection b) (o d z : V) :
    Continuous (Function.uncurry (slope F.A o d z)) := by
  have h := F.ha
  unfold Function.uncurry slope diff
  fun_prop

theorem slope_bound (F : Connection b) (o d z y : V) (t : ℝ) :
    |slope F.A o d z y t| ≤ ‖z‖*(2*F.M) :=
  (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
    (diff_bound F _ _) (norm_nonneg _))

theorem short_step (d z : V) {t : ℝ} (ht : t∈Ioc (0:ℝ) 1) :
    ‖d+t • z‖≤‖d‖+‖z‖ := by
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) ht.2)

variable {B : Connection (frame hr)} (hB : Controlled B U)
include hB
theorem slope_price (o d z : V) {t : ℝ} (ht : t∈Ioc (0:ℝ) 1) :
    (∫ y,slope B.A o d z y t^2 ∂cellVolume (frame hr)) ≤
      ‖z‖^2*((‖d‖+‖z‖)^2*U) := by
  have hi : Integrable (fun y => slope B.A o d z y t^2) (cellVolume (frame hr)) := by
    have hc : Continuous (fun y => slope B.A o d z y t) :=
      (slope_cont B o d z).comp (continuous_id.prodMk continuous_const)
    apply bounded_int _ (hc.pow 2).aestronglyMeasurable (B:=(‖z‖*(2*B.M))^2)
    intro y
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (slope_bound ..) _
  apply le_trans _ (mul_le_mul_of_nonneg_left ((control_diff hB o (d+t • z)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (short_step d z ht) 2)
      hB.nonneg)) (sq_nonneg ‖z‖))
  rw [←integral_const_mul]
  apply integral_mono hi ((diff_int B o (d+t • z)).const_mul _)
  intro y
  dsimp only
  rw [←mul_pow,←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ..) _

theorem residual_price (o d z : V) :
    Integrable (fun y => residual B.A o d z y^2) (cellVolume (frame hr)) ∧
    (∫ y,residual B.A o d z y^2 ∂cellVolume (frame hr)) ≤ ‖z‖^2*((‖d‖+‖z‖)^2*U) :=
  segment_bound _ _ (slope_cont B o d z).measurable (slope_bound B o d z)
    (fun _ ht => slope_price hB o d z ht)

end UV.SlabPhoton.Periodic

end

/-! Exact marked Wilson phase. The periodic coboundary keeps every lattice image and leaves the trace invariant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.RelativeSoft.Chord
variable {R : ℝ} {hr : 0<R} {B : Connection (frame hr)}

def anchor (R : ℝ) (B : V → V) (o x y : V) := ⟪arm R (x-o),B (y+o)⟫
def link (R : ℝ) (B : V → V) (o x u z y : V) :=
  line B (x+y) z + (anchor R B o x y-anchor R B o u y)

def offset (R : ℝ) (B : V → V) (o d z y : V) :=
  ⟪miss R d z,B (y+o)⟫

theorem link_cont (B : Connection (frame hr)) (o x u z : V) :
    Continuous (link R B.A o x u z) := by
  have h := B.ha
  have hc : Continuous (fun y => line B.A (x+y) z) := by
    unfold line
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    fun_prop
  unfold link anchor
  fun_prop

theorem residual_eq (B : Connection (frame hr)) (o x z y : V)
    (w : Net (frame hr)) :
    residual B.A o ((w:V)+(x-o)) z y = line B.A (x+y) z - ⟪z,B.A (y+o)⟫ := by
  have h (t : ℝ) : slope B.A o ((w:V)+(x-o)) z y t =
      ⟪z,B.A (x+y+t • z)⟫ - ⟪z,B.A (y+o)⟫ := by
    rw [slope,diff,show y+o+(w+(x-o)+t • z)=(w:V)+(x+y+t • z) by abel,
      B.periodic w,inner_sub_right]
  have hc := B.ha
  have ht : Continuous (fun t : ℝ => ⟪z,B.A (x+y+t • z)⟫) := by fun_prop
  have hi : Integrable (fun t : ℝ => ⟪z,B.A (x+y+t • z)⟫) segmentLaw :=
    ht.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [residual,line,intervalIntegral.integral_of_le zero_le_one]
  simp_rw [h]
  rw [integral_sub hi (integrable_const _),integral_const,segment_one,one_smul]
  rfl

theorem link_formula (B : Connection (frame hr)) (o x u y : V) (w v : Net (frame hr)) :
    link R B.A o x u (path x u v) y =
      residual B.A o (path o x w) (path x u v) y + offset R B.A o (path o x w) (path x u v) y := by
  have he : path o x w + path x u v=((w+v:Net (frame hr)):V)+(u-o) := by
    rw [path,path,Submodule.coe_add]
    abel
  rw [link,offset,miss,he,arm_period hr]
  unfold path
  rw [arm_period hr,residual_eq,inner_sub_left,inner_sub_left,anchor,anchor]
  ring

end UV.SlabPhoton.Periodic

end

/-! The exact winding mark has a volume independent integrated square after subtracting the periodic root gauge. Its constant term is paid for by the first nonzero Maxwell mode. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


variable {R U : ℝ} {hr : 0<R} {B : Connection (frame hr)} (hB : Controlled B U)

theorem offset_point (B : Connection (frame hr)) (o d z y : V) :
    offset R B.A o d z y ^2 ≤ ‖miss R d z‖^2*‖B.A (y+o)‖^2 := by
  rw [←mul_pow,←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ..) 2

include hB
theorem offset_price (o d z : V) :
    Integrable (fun y => offset R B.A o d z y^2) (cellVolume (frame hr)) ∧
    (∫ y,offset R B.A o d z y^2 ∂cellVolume (frame hr)) ≤ ‖z‖^2*((‖d‖+‖z‖)^2*U) := by
  have hi := (base_int B o).const_mul (‖miss R d z‖^2)
  have hc := B.ha
  have hg : Integrable (fun y => offset R B.A o d z y^2) (cellVolume (frame hr)) :=
    hi.mono' (by unfold offset;fun_prop)
      (ae_of_all _ fun y => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (offset_point ..))
  refine ⟨hg,(integral_mono hg hi (offset_point B o d z)).trans ?_⟩
  rw [integral_const_mul]
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (miss_norm hr d z) 2)
    (control_at hB o) (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).trans_eq
  field_simp

theorem mark_price (o x u : V) (v : Net (frame hr)) :
    let z := path x u v
    let f := fun y => link R B.A o x u z y ^2
    Integrable f (cellVolume (frame hr)) ∧
      (∫ y,f y ∂cellVolume (frame hr))≤
        8*U*(‖z‖^2*sep (frame hr) o x^2+‖z‖^4) := by
  intro z f
  obtain ⟨w,hw⟩ := short (frame hr) o x
  let d := path o x w
  let α := residual B.A o d z
  let β := offset R B.A o d z
  obtain ⟨h₁,h₂⟩ := residual_price hB o d z
  obtain ⟨h₃,h₄⟩ := offset_price hB o d z
  have h (y) : f y≤ 2*(α y^2+β y^2) := by
    unfold f z
    rw [link_formula B o x u y w v]
    change (α y+β y)^2 ≤ _
    nlinarith [sq_nonneg (α y-β y)]
  have hi := (h₁.add h₃).const_mul 2
  have hf : Integrable f (cellVolume (frame hr)) :=
    hi.mono' ((link_cont B o x u z).pow 2).aestronglyMeasurable
      (ae_of_all _ fun y => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (h y))
  refine ⟨hf,(integral_mono hf hi h).trans ?_⟩
  simp only [Pi.add_def,integral_const_mul,integral_add h₁ h₃]
  rw [hw]
  change _ ≤ 8*U*(‖z‖^2*‖d‖^2+‖z‖^4)
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg ‖z‖) hB.nonneg)
    (sq_nonneg (‖d‖-‖z‖))]

end UV.SlabPhoton.Periodic

end

/-! Exact finite Wilson differences at arbitrary phase. The symmetric difference gains two marks without any small phase assumption. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


def unit (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)
theorem unit_size (x : ℝ) : ‖unit x‖=1 := Complex.norm_exp_ofReal_mul_I x
theorem unit_add (x y : ℝ) : unit (x+y)=unit x*unit y := by
  rw [unit,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

theorem unit_lip (x : ℝ) : ‖unit x-1‖≤|x| := by
  let z := (x:ℂ)*Complex.I
  let f (t : ℝ) := Complex.exp ((t:ℂ)*z)
  have h (t : ℝ) : HasDerivAt f (f t*(1*z)) t :=
    ((Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const z).cexp
  have hs (t : ℝ) : ‖f t‖=1 := by
    unfold f
    rw [show (t:ℂ)*z=((t*x:ℝ):ℂ)*Complex.I by simp [z,mul_assoc]]
    exact unit_size _
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01' (f:=f)
    (f':=fun t => f t*(1*z)) (C:=|x|) (fun t _ => (h t).hasDerivWithinAt)
    (fun t _ => by simp [hs,z])
  simpa [f,z,unit] using hh

theorem unit_second (x : ℝ) : ‖(unit x-1)+(unit (-x)-1)‖≤x^2 := by
  have he : unit x * unit (-x)=1 := by rw [←unit_add,add_neg_cancel];simp [unit]
  have h : (unit x-1)+(unit (-x)-1) = -((unit x-1)*(unit (-x)-1)) := by
    linear_combination he
  rw [h,norm_neg,norm_mul]
  apply (mul_le_mul (unit_lip _) (unit_lip _) (norm_nonneg _) (abs_nonneg _)).trans_eq
  rw [abs_neg,←pow_two,sq_abs]

end UV.SlabPhoton.Periodic

end

/-! Cauchy–Schwarz at a single link pays only the phase square. The two marked lines in the resolvent need no independence assumption. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


variable {W : Type} {k : W → ℝ} {f : W → ℂ} {J : W → ℝ} 
    (hn : ∀ w,0≤k w) (hb : ∀ w,‖f w‖≤k w)

include hn hb
theorem difference_aux {g : W → ℂ} (hg : ∀ w,‖g w-1‖≤|J w|) (s : Finset W) :
    ‖(∑ w∈s,g w*f w) - (∑ w∈s,f w)‖^2 ≤ (∑ w∈s,k w)*(∑ w∈s,k w*J w^2) := by
  apply le_trans _ (Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (r:=fun w => k w*|J w|) (fun w _ => hn w)
    (fun w _ => mul_nonneg (hn w) (sq_nonneg _))
    (fun w _ => by rw [mul_pow,sq_abs];ring))
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro w _
  rw [show g w*f w-f w=(g w-1)*f w by ring,norm_mul,mul_comm]
  exact mul_le_mul (hb w) (hg w) (norm_nonneg _) (hn w)

theorem combined_aux (J : W → ℝ) (s : Finset W) :
    ‖((∑ w∈s,unit (J w)*f w) - (∑ w∈s,f w))+
      ((∑ w∈s,unit (-J w)*f w) - (∑ w∈s,f w))‖ ≤ ∑ w∈s,k w*J w^2 := by
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro w _
  rw [show unit (J w)*f w-f w+(unit (-J w)*f w-f w)=
    f w*((unit (J w)-1)+(unit (-J w)-1)) by ring,norm_mul]
  exact mul_le_mul (hb w) (unit_second _) (norm_nonneg _) (hn w)

theorem winding_bounds {A B C : ℂ} (hk : Summable k) (hj : Summable (fun w => k w*J w^2))
    (ha : HasSum f A) (hp : HasSum (fun w => unit (J w)*f w) B)
    (hm : HasSum (fun w => unit (-J w)*f w) C) :
    let D := ∑' w,k w
    let L := ∑' w,k w*J w^2
    ‖B-A‖^2 ≤ D*L ∧ ‖C-A‖^2 ≤ D*L ∧ ‖(B-A)+(C-A)‖≤L := by
  intro D L
  have hu := Tendsto.mul hk.hasSum hj.hasSum
  have ht := Tendsto.sub hp ha
  have hs := Tendsto.sub hm ha
  exact ⟨le_of_tendsto_of_tendsto' (ht.norm.pow 2) hu
      (difference_aux (J:=J) hn hb (fun w => unit_lip (J w))),
    le_of_tendsto_of_tendsto' (hs.norm.pow 2) hu (difference_aux (J:=J) hn hb
      (fun w => (unit_lip (-J w)).trans_eq (abs_neg _))),
    le_of_tendsto_of_tendsto' (ht.add hs).norm hj.hasSum (combined_aux hn hb J)⟩

end UV.SlabPhoton.Periodic

end

/-! The full marked winding sum exists at every shift. The rough bound involving the background amplitude is used only to justify summation and integration on a fixed torus. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.BoundedHop UV.RelativeSoft.Chord
variable {R a : ℝ} {hr : 0<R} (B : Connection (frame hr)) (e : ℝ) (o x u : V)

def price (a : ℝ) (v : Net (frame hr)) (y : V) :=
  liftSize a (path x u v) * (e*link R B.A o x u (path x u v) y)^2

def toll (a : ℝ) (y : V) := ∑' v,price B e o x u a v y

theorem price_nn (v : Net (frame hr)) (y : V) : 0≤price B e o x u a v y :=
  mul_nonneg (lift_nn ..) (sq_nonneg _)

def armLimit (R : ℝ) (o x u : V) := ‖arm R (x-o)‖+‖arm R (u-o)‖

theorem link_size (z y : V) :
    |link R B.A o x u z y| ≤ B.M*‖z‖+B.M*armLimit R o x u := by
  have h (p : V) : |anchor R B.A o p y| ≤ ‖arm R (p-o)‖*B.M :=
    (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (B.hb _) (norm_nonneg _))
  apply (abs_add_le ..).trans
  refine add_le_add (line_size B.hb (x+y) z) ?_
  apply (abs_sub ..).trans
  exact (add_le_add (h x) (h u)).trans_eq (by unfold armLimit;ring)

theorem link_series (hb : Spaced (frame hr)) (ha : 0<a) :
    ∃ g : Net (frame hr) → ℝ,Summable g ∧
      ∀ v y,‖price B e o x u a v y‖≤g v := by
  let D := armLimit R o x u
  let K := fun v : Net (frame hr) => liftSize a (path x u v)
  let C := 2*e^2*B.M^2
  have ht : Summable K := lift_sum _ ha (u-x)
  have h := ((folded_moment hb ha x u 2).1.add (ht.mul_left (D^2))).mul_left C
  refine ⟨_,h,?_⟩
  intro v y
  let z := path x u v
  rw [Real.norm_of_nonneg (price_nn ..)]
  have hh : link R B.A o x u z y ^ 2 ≤ 2*B.M^2*(‖z‖^2+D^2) := by
    rw [←sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (link_size B o x u z y) 2).trans ?_
    change (B.M*‖z‖+B.M*D)^2 ≤ _
    nlinarith [sq_nonneg (B.M*(‖z‖-D))]
  change K v * (e*link R B.A o x u z y)^2 ≤ C * (‖z‖^2*K v+D^2*K v)
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (sq_nonneg e))
    (show 0≤K v from lift_nn ..)).trans_eq
  unfold C;ring

theorem price_sum (hb : Spaced (frame hr)) (ha : 0<a) (y : V) :
    Summable (fun v => price B e o x u a v y) := by
  obtain ⟨g,hg,h⟩ := link_series B e o x u hb ha
  exact hg.of_norm_bounded (fun v => h v y)

theorem toll_int (hb : Spaced (frame hr)) (ha : 0<a) :
    Integrable (toll B e o x u a) (cellVolume (frame hr)) := by
  obtain ⟨g,hg,h⟩ := link_series B e o x u hb ha
  have hc (v) : Continuous (price B e o x u a v) :=
    continuous_const.mul ((continuous_const.mul (link_cont B o x u _)).pow 2)
  have ht : Continuous (toll B e o x u a) := continuous_tsum hc hg h
  apply bounded_int _ ht.aestronglyMeasurable (B:=∑' v,g v)
  intro y
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (price_sum B e o x u hb ha y).norm).trans
    ((price_sum B e o x u hb ha y).norm.tsum_le_tsum (fun v => h v y) hg)

end UV.SlabPhoton.Periodic

end

/-! After averaging, the winding cost uses only the quadratic input, the physical width and the periodic separation from the root. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.BoundedHop
variable {R a U : ℝ} {hr : 0<R} {B : Connection (frame hr)}
    (hB : Controlled B U) (e : ℝ) (o x u : V)

def expense (a : ℝ) (n : ℕ) := liftCost a n*pixels (2*a)
theorem expense_nn (a : ℝ) (n : ℕ) : 0≤expense a n :=
  mul_nonneg (lift_cost_pos ..) (pixels_nonneg _)

def meter (b : Frame) (a : ℝ) (o x u : V) (v : Net b) :=
  (‖path x u v‖^2*liftSize a (path x u v))*sep b o x^2+
  ‖path x u v‖^4*liftSize a (path x u v)

theorem meter_sum {b : Frame} (hb : Spaced b) (ha : 0<a) :
    Summable (meter b a o x u) ∧
    (∑' v,meter b a o x u v) ≤ expense a 2*sep b o x^2 + expense a 4 := by
  obtain ⟨hs,hu⟩ := folded_moment hb ha x u 2
  obtain ⟨ht,hv⟩ := folded_moment hb ha x u 4
  refine ⟨(hs.mul_right _).add ht,?_⟩
  unfold meter
  rw [tsum_add (hs.mul_right _) ht,tsum_mul_right]
  exact add_le_add (mul_le_mul_of_nonneg_right hu (sq_nonneg _)) hv

include hB
theorem mark_integral (a : ℝ) (v : Net (frame hr)) :
    Integrable (price B e o x u a v) (cellVolume (frame hr)) ∧
    (∫ y,price B e o x u a v y ∂cellVolume (frame hr)) ≤
      8*e^2*U*meter (frame hr) a o x u v := by
  obtain ⟨hi,hh⟩ := mark_price hB o x u v
  simp only [price,mul_pow]
  refine ⟨(hi.const_mul (e^2)).const_mul _,?_⟩
  rw [integral_const_mul,integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
    (lift_nn a (path x u v))).trans_eq
  unfold meter;ring

theorem toll_price (hb : Spaced (frame hr)) (ha : 0<a) :
    (∫ y,toll B e o x u a y ∂cellVolume (frame hr)) ≤
      8*e^2*U*(expense a 2*sep (frame hr) o x^2+expense a 4) := by
  let μ := cellVolume (frame hr)
  let f := price B e o x u a
  have hi : ∀ v,Integrable (f v) μ := fun v => (mark_integral hB e o x u a v).1
  obtain ⟨hs,hv⟩ := meter_sum o x u hb ha
  have hm := hs.mul_left (8*e^2*U)
  have ht : Summable (fun v => ∫ y,f v y ∂μ) :=
    hm.of_nonneg_of_le (fun v => integral_nonneg fun y => price_nn ..)
      (fun v => (mark_integral hB e o x u a v).2)
  have hu : Summable (fun v => ∫ y,‖f v y‖ ∂μ) := by
    simp only [f,Real.norm_of_nonneg (price_nn ..)]
    exact ht
  unfold toll
  rw [←integral_tsum_of_summable_integral_norm hi hu]
  apply (ht.tsum_le_tsum (fun v => (mark_integral hB e o x u a v).2) hm).trans
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hv (mul_nonneg (by positivity) hB.nonneg)

end UV.SlabPhoton.Periodic

end

/-! Exponential endpoint weights absorb the squared distance from a root. The final coefficient is independent of R and all quadrature choices. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open FiniteHop Real
variable {R a m U : ℝ} {hr : 0<R} {B : Connection (frame hr)} {I : Type} {ε : ℝ}
  (P : Partition (frame hr) ε I) (hm : 0<m) (e : ℝ)
def fees (P : Partition (frame hr) ε I) (B : Connection (frame hr)) (a m e : ℝ)
    (o : I × Fin 4) (y : V) : Table (I × Fin 4) :=
  Matrix.of fun i j => factor P m i j * toll B e (P.pt o.1) (P.pt i.1) (P.pt j.1) a y
def allowance (a s : ℝ) := expense a 2*(2/s^2) + expense a 4
def budgetConstant (a : ℝ) (hm : 0<m) := (8/m)*allowance a ((chooseRates a hm).s/2)

theorem allowance_nn (a s : ℝ) : 0≤allowance a s :=
  add_nonneg (mul_nonneg (expense_nn ..) (by positivity)) (expense_nn ..)
theorem budget_nn (a : ℝ) : 0≤budgetConstant a hm :=
  mul_nonneg (by positivity) (allowance_nn ..)

theorem squared_price {s t : ℝ} (hs : 0<s) (ht : 0≤t) :
    t^2≤(2/s^2)*exp (s*t) := by
  have h := pow_div_factorial_le_exp (s*t) (mul_nonneg hs.le ht) 2
  norm_num [Nat.factorial] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith

theorem pair_price (a : ℝ) {s d f : ℝ} (hs : 0<s) (hd : 0≤d) (hf : 0≤f) :
    expense a 2*d^2 + expense a 4 ≤ allowance a s * exp (s*d) * exp (s*f) := by
  apply le_trans _ (le_mul_of_one_le_right
    (mul_nonneg (allowance_nn ..) (exp_pos _).le) (one_le_exp (by positivity)))
  rw [allowance,add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (squared_price hs hd) (expense_nn ..))
    (le_mul_of_one_le_right (expense_nn ..) (one_le_exp (by positivity)))

theorem mark_budget (ha : 0<a) (hb : Spaced (frame hr)) (hB : Controlled B U)
    (o : I × Fin 4) :
    Budget (cellVolume (frame hr)) (mesh P) ((chooseRates a hm).s/2) o
      (budgetConstant a hm * e^2 * U) (fees P B a m e o) := by
  let M := mesh P
  refine ⟨mul_nonneg (mul_nonneg (budget_nn hm a) (sq_nonneg _)) hB.nonneg,?_,?_⟩
  · intro i j
    exact (toll_int B e _ _ _ hb ha).const_mul _
  intro i j
  simp only [fees,Matrix.of_apply,integral_const_mul]
  apply (mul_le_mul_of_nonneg_left
    (toll_price hB e (P.pt o.1) (P.pt i.1) (P.pt j.1) hb ha) (factor_pos P hm i j)).trans
  have h := pair_price a (half_pos (chooseRates a hm).s0) (M.d0 o i) (M.d0 o j)
  have hu := hB.nonneg
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (show 0≤8*e^2*U by positivity)) (factor_pos P hm i j)).trans_eq
  unfold budgetConstant reach factor M
  ring

end UV.SlabPhoton.Periodic

end

/-! At a fixed root the same periodic twist acts on every winding. The Wilson increment has opposite signs in the two physical backgrounds. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.RelativeSoft.Chord
variable {b : Frame} {F G H B : Connection b}
def angle (e s : ℝ) := ((e*s:ℝ):ℂ)*Complex.I

theorem line_int (F : Connection b) (x z : V) :
    IntervalIntegrable (fun t => ⟪z,F.A (x+t • z)⟫) volume 0 1 := by
  have h := F.ha
  exact (show Continuous (fun t : ℝ => ⟪z,F.A (x+t • z)⟫) by fun_prop).intervalIntegrable _ _

theorem line_plus (hp : ∀ p,G.A p=F.A p+B.A p) (x z : V) :
    line G.A x z = line F.A x z + line B.A x z := by
  simp only [line,hp,inner_add_right]
  exact intervalIntegral.integral_add (line_int F x z) (line_int B x z)

theorem line_minus (hm : ∀ p,H.A p=F.A p-B.A p) (x z : V) :
    line H.A x z = line F.A x z - line B.A x z := by
  simp only [line,hm,inner_sub_right]
  exact intervalIntegral.integral_sub (line_int F x z) (line_int B x z)

def pivot (R e : ℝ) (B : V → V) (o x y : V) := angle e (anchor R B o x y)

theorem entry_plus (hp : ∀ p,G.A p=F.A p+B.A p) (R a e : ℝ)
    (o x u z y : V) (i j : Fin 4) :
    unit (e*link R B.A o x u z y)*liftedEntry a e F.A (x+y) z i j =
      Complex.exp (pivot R e B.A o x y-pivot R e B.A o u y) *
        liftedEntry a e G.A (x+y) z i j := by
  change Complex.exp (angle e (link R B.A o x u z y)) *
    (Complex.exp (angle e (line F.A (x+y) z))*_) =
    _ * (Complex.exp (angle e (line G.A (x+y) z))*_)
  rw [←mul_assoc,←Complex.exp_add,←mul_assoc,←Complex.exp_add,line_plus hp]
  congr 2
  simp only [pivot,angle,link,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub]
  ring

theorem entry_minus (hm : ∀ p,H.A p=F.A p-B.A p) (R a e : ℝ)
    (o x u z y : V) (i j : Fin 4) :
    unit (-(e*link R B.A o x u z y))*liftedEntry a e F.A (x+y) z i j =
      Complex.exp (-pivot R e B.A o x y - -pivot R e B.A o u y) *
        liftedEntry a e H.A (x+y) z i j := by
  change Complex.exp (((-(e*link R B.A o x u z y):ℝ):ℂ)*Complex.I) *
    (Complex.exp (angle e (line F.A (x+y) z))*_) =
    _ * (Complex.exp (angle e (line H.A (x+y) z))*_)
  rw [←mul_assoc,←Complex.exp_add,←mul_assoc,←Complex.exp_add,line_minus hm]
  congr 2
  simp only [pivot,angle,link,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_neg]
  ring

end UV.SlabPhoton.Periodic

end

/-! Both variations of a full periodic spin entry with arbitrary smooth background. In particular, the winding integral is never replaced by its zero image. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


variable {R a : ℝ} {hr : 0<R} {F B G H : Connection (frame hr)}

theorem wound_estimate (hb : Spaced (frame hr)) (ha : 0<a)
    (hp : ∀ p,G.A p=F.A p+B.A p) (hm : ∀ p,H.A p=F.A p-B.A p)
    (e : ℝ) (o x u y : V) (i j : Fin 4) :
    let K := fun (A : V → V) => endpointSpin (frame hr) a e A (x+y) (u+y) (i,j)
    let p := fun r => pivot R e B.A o r y
    let L := ∑' w : Net (frame hr),liftSize a (path x u w)
    let D := toll B e o x u a y
    let P := Complex.exp (p x-p u)*K G.A-K F.A
    let N := Complex.exp (-p x - -p u)*K H.A-K F.A
    ‖P‖^2≤L*D ∧ ‖N‖^2≤L*D ∧ ‖P+N‖≤D := by
  intro K p L D P N
  let W := Net (frame hr)
  let f (A : V → V) (w : W) := liftedEntry a e A (x+y) (path x u w) i j
  let J (w : W) := e*link R B.A o x u (path x u w) y
  let k (w : W) := liftSize a (path x u w)
  have hf (A : V → V) : HasSum (f A) (K A) := by
    simpa only [f,K,path,add_sub_add_right_eq_sub] using
      endpoint_entry_limit (frame hr) ha e A (x+y) (u+y) i j
  have h₁ : HasSum (fun w => unit (J w)*f F.A w)
      (Complex.exp (p x-p u)*K G.A) := by
    simp only [J,f,entry_plus hp]
    exact (hf G.A).mul_left _
  have h₂ : HasSum (fun w => unit (-J w)*f F.A w)
      (Complex.exp (-p x - -p u)*K H.A) := by
    simp only [J,f,entry_minus hm]
    exact (hf H.A).mul_left _
  have h : Summable k := lift_sum _ ha (u-x)
  exact winding_bounds (k:=k) (J:=J) (f:=f F.A)
    (fun _ => lift_nn ..) (fun _ => lift_entry_le ha ..) h
    (price_sum B e o x u hb ha y) (hf F.A) h₁ h₂

theorem scale_estimate {L D Z r : ℝ} {P N : ℂ}
    (hr : 0≤r) (hd : 0≤D) (hl : r*L≤Z)
    (h : ‖P‖^2≤L*D ∧ ‖N‖^2≤L*D ∧ ‖P+N‖≤D) :
    ‖(r:ℂ)*P‖^2≤Z*(r*D) ∧ ‖(r:ℂ)*N‖^2≤Z*(r*D) ∧
      ‖(r:ℂ)*P+(r:ℂ)*N‖≤r*D := by
  have hh (x : ℂ) (hx : ‖x‖^2≤L*D) : ‖(r:ℂ)*x‖^2≤Z*(r*D) := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr,mul_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_right hl (mul_nonneg hr hd))
    exact (mul_le_mul_of_nonneg_left hx (sq_nonneg r)).trans_eq (by ring)
  refine ⟨hh P h.1,hh N h.2.1,?_⟩
  rw [←mul_add,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left h.2.2 hr

end UV.SlabPhoton.Periodic

end

/-! Apply the diagonal gauge cancellation to the very same quadrature as the physical determinant. The single scalar shift controls the entire second difference. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open FiniteHop
open scoped ComplexConjugate
variable {R a m ε U : ℝ} {hr : 0<R} {F B G H : Connection (frame hr)}
    {I : Type} (P : Partition (frame hr) ε I)
    (hb : Spaced (frame hr)) (ha : 0<a) (hm : 0<m)
    (hp : ∀ p,G.A p=F.A p+B.A p) (hn : ∀ p,H.A p=F.A p-B.A p)
    (e : ℝ)
include hb ha hp hn

theorem model_anchor (y : V) (o : I × Fin 4) :
    Anchored (chooseRates a hm) (mesh P) (model P y e F.A a m)
      (model P y e G.A a m) (model P y e H.A a m) (fees P B a m e o y) := by
  let p (i : I × Fin 4) := pivot R e B.A (P.pt o.1) (P.pt i.1) y
  have hg : pureGauge p := by
    intro i
    simp [p,pivot,angle]
  let plus := twist p (model P y e G.A a m)-model P y e F.A a m
  let minus := twist (-p) (model P y e H.A a m)-model P y e F.A a m
  let K := bare (chooseRates a hm) (mesh P)
  let Q := fees P B a m e o y
  have h (i j) : ‖plus i j‖^2≤K i j*Q i j ∧ ‖minus i j‖^2≤K i j*Q i j ∧
      ‖plus i j+minus i j‖≤Q i j := by
    have hd : 0≤toll B e (P.pt o.1) (P.pt i.1) (P.pt j.1) a y :=
      tsum_nonneg (fun _ => price_nn ..)
    have hg := scale_estimate (factor_pos P hm i j) hd (weighted_lifts P ha hm hb i j)
      (wound_estimate hb ha hp hn e (P.pt o.1) (P.pt i.1) (P.pt j.1) y i.2 j.2)
    simp only [plus,minus,Matrix.sub_apply,twist_apply,Pi.neg_apply,
      model_entry P y e G,model_entry P y e H,model_entry P y e F]
    simpa only [K,Q,fees,Matrix.of_apply,sample,p,mul_sub,mul_left_comm (factor P m i j:ℂ)]
      using hg
  exact ⟨p,hg,fun i j => (h i j).1,fun i j => (h i j).2.1,fun i j => (h i j).2.2⟩

theorem selected [Fintype I] [DecidableEq I] (he : ε≤1) (hB : Controlled B U) :
    ∃ y, |radial (model P y e G.A a m) 1+radial (model P y e H.A a m) 1 -
      2*radial (model P y e F.A a m) 1| ≤
      4*rate (chooseRates a hm)*(budgetConstant a hm*e^2*U) := by
  exact shift_estimate (D:=chooseRates a hm) (cell_ne (frame hr))
    (mesh_row P (show (0:ℝ)<1 by norm_num) he) (mesh_row P (half_pos (chooseRates a hm).s0) he)
    (mesh_total P) (mark_budget P hm e ha hb hB)
    (fun y => ⟨sized P y ha e hm F hb,sized P y ha e hm G hb,
      sized P y ha e hm H hb,model_anchor P hb ha hm hp hn e y⟩)

end UV.SlabPhoton.Periodic

end

/-! An unexpanded real-charge estimate for every positive mass. All meshes and common shifts have disappeared from the statement. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open FiniteHop
variable {R a m U : ℝ} {hr : 0<R} {F B G H : Connection (frame hr)}

def fullConstant (a : ℝ) (hm : 0<m) := 4*rate (chooseRates a hm)*budgetConstant a hm
theorem full_nn (a : ℝ) (hm : 0<m) : 0≤fullConstant a hm :=
  mul_nonneg (mul_nonneg (by norm_num) (rate_nonneg _)) (budget_nn hm a)

theorem exact_second_difference (hR : 1≤R) (ha : 0<a) (hm : 0<m)
    (hp : ∀ p,G.A p=F.A p+B.A p) (hn : ∀ p,H.A p=F.A p-B.A p)
    (hB : Controlled B U) (e : ℝ) :
    |logAt ha e m G + logAt ha e m H - 2*logAt ha e m F| ≤ fullConstant a hm*e^2*U := by
  classical
  have hb := period_gap hr hR
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he (n : ℕ) : ε n≤1 := by
    rw [show ε n=1/((n:ℝ)+1) from rfl,div_le_iff₀ (by positivity)]
    simp
  choose s hs using fun n => exists_partition (frame hr) (show 0<ε n by unfold ε; positivity)
  let P := fun n => Classical.choice (hs n)
  choose y hy using fun n => selected (P n) hb ha hm hp hn e (he n) hB
  have h (A : Connection (frame hr)) := recover_log hb ha e m A P hε y
  have ht := ((h G).add (h H)).sub ((h F).const_mul 2)
  exact (le_of_tendsto ht.abs (Eventually.of_forall hy)).trans_eq (by unfold fullConstant;ring)

end UV.SlabPhoton.Periodic

end

/-! The spatial period is 2πR. Pullback to the dimensionless Haar torus, including its normalization, is proved on the physical fundamental domain. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency) UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


variable {R : ℝ} (hr : 0<R)
def chart (R : ℝ) (x : V) := coverPoint (R⁻¹ • x)
def vol (hr : 0<R) := (cellVolume (frame hr)).real univ
theorem vol_pos : 0<vol hr := cell_pos (frame hr)

theorem chart_add (R : ℝ) (x y : V) : chart R (x+y)=chart R x+chart R y := by
  funext j
  simp only [chart,smul_add,coverPoint,PiLp.add_apply,AddCircle.coe_add,Pi.add_apply]

theorem chart_cont (R : ℝ) : Continuous (chart R) := by
  apply continuous_pi
  intro j
  apply (AddCircle.continuous_mk' (2*π)).comp
  change Continuous (fun x : V => (R⁻¹ • x) j)
  fun_prop

theorem chart_period (w : Net (frame hr)) (x : V) : chart R ((w:V)+x)=chart R x := by
  rw [chart_add]
  have he : chart R (w:V)=0 := by
    funext j
    obtain ⟨n,hn⟩ := grid hr w j
    change (((R⁻¹ • (w:V)) j:ℝ):AddCircle (2*π))=0
    rw [PiLp.smul_apply,smul_eq_mul,hn,
      show R⁻¹*((n:ℝ)*(2*π*R))=n • (2*π) by rw [zsmul_eq_mul];field_simp,
      AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero]
  rw [he,zero_add]

include hr in
theorem chart_onto (X : Torus) : ∃ x : V,chart R x=X := by
  have h (j : Fin 4) : ∃ r : ℝ,(r:AddCircle (2*π))=X j :=
    QuotientAddGroup.mk_surjective _
  choose r hr' using h
  refine ⟨R • (WithLp.toLp 2 r:V),?_⟩
  rw [chart,inv_smul_smul₀ hr.ne']
  exact funext hr'

end UV.SlabPhoton.Harmonics

end

/-! Averaging continuous observables on the physical cell equals Haar integration times the full physical volume. Character orthogonality therefore has exactly the needed normalization. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency) UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


local instance : Fact (0<(2:ℝ)*π) := ⟨by positivity⟩
variable {R : ℝ} (hr : 0<R)

theorem cell_haar (f : ContinuousField) :
    (∫ x, f (chart R x) ∂cellVolume (frame hr)) =
      vol hr * ∫ X,f X ∂normalizedTorusVolume := by
  let μ := cellVolume (frame hr)
  let ν := normalizedTorusVolume
  haveI : ν.IsAddLeftInvariant := by unfold ν normalizedTorusVolume;infer_instance
  have hp (X : Torus) : (∫ x,f (chart R x+X) ∂μ)=∫ x,f (chart R x) ∂μ := by
    obtain ⟨y,rfl⟩ := chart_onto hr X
    simp_rw [←chart_add]
    exact invariant (b:=frame hr) (fun x => f (chart R x)) (f.continuous.comp (chart_cont _))
      (fun w x => by rw [chart_period hr]) y
  have hi : Integrable (Function.uncurry (fun x X => f (chart R x+X))) (μ.prod ν) := by
    have hc : Continuous (fun p : V × Torus => f (chart R p.1+p.2)) :=
      f.continuous.comp (((chart_cont _).comp continuous_fst).add continuous_snd)
    exact bounded_int _ hc.aestronglyMeasurable (B:=‖f‖) fun _ =>
      (Real.norm_eq_abs _).symm.le.trans (f.norm_coe_le_norm _)
  have h := integral_integral_swap hi
  simp_rw [hp] at h
  have ha (x : V) : (∫ X,f (chart R x+X) ∂ν) = ∫ X,f X ∂ν :=
    integral_add_left_eq_self (μ:=ν) f _
  simp_rw [ha] at h
  rw [integral_const,integral_const,show ν.real univ=1 by simp [measureReal_def],one_smul,smul_eq_mul] at h
  exact h.symm

def shape (R : ℝ) (k : MeanZeroMode) (x : V) := realTorusMode k (chart R x)
theorem shape_cont (R : ℝ) (k : MeanZeroMode) : Continuous (shape R k) :=
  (realTorusMode k).continuous.comp (chart_cont R)
theorem shape_bound (R : ℝ) (k : MeanZeroMode) (x : V) : |shape R k x|≤‖realTorusMode k‖ :=
  (Real.norm_eq_abs _).symm.le.trans ((realTorusMode k).norm_coe_le_norm _)
theorem shape_period (k : MeanZeroMode) (w : Net (frame hr)) (x : V) :
    shape R k ((w:V)+x)=shape R k x := by rw [shape,chart_period hr];rfl

theorem shape_sq (k l : MeanZeroMode) :
    (∫ x,shape R k x * shape R l x ∂cellVolume (frame hr)) =
      vol hr*(if k=l then 1 else 0) := by
  rw [←real_mode_integral_orthonormal]
  exact cell_haar hr (realTorusMode k * realTorusMode l)

end UV.SlabPhoton.Harmonics

end

/-! The two real Fourier slots at k and −k rotate together under physical translation. Only nonzero momenta enter. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency) UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


open private negativeMode firstActive_neg firstActive_nonzero from UV.ContinueCurvatureModes

def mate (k : MeanZeroMode) : MeanZeroMode := ⟨-k.1,neg_ne_zero.mpr k.2⟩
theorem mate_injective : Function.Injective mate :=
  fun _ _ h => Subtype.ext (neg_injective (congrArg Subtype.val h))
theorem reverse_phase (k : TorusMode) (x : V) : phaseLinear (-k) x= -phaseLinear k x := by
  simp [phaseLinear_apply,Finset.sum_neg_distrib]

theorem shape_read (R : ℝ) (k : MeanZeroMode) (x : V) :
    shape R k x = if 0<k.1 (firstActive k) then sqrt 2*cos (phaseLinear k (R⁻¹ • x))
      else -sqrt 2*sin (phaseLinear k (R⁻¹ • x)) := by
  rw [shape,chart,realTorusMode_cover_eq,modeOnCover]
  split
  · rfl
  rw [reverse_phase,Real.sin_neg,smul_eq_mul,mul_neg,neg_mul]

def turn (R : ℝ) (d : V) (k : MeanZeroMode) := phaseLinear k (R⁻¹ • d)
def horizontal (R : ℝ) (d : V) (k : MeanZeroMode) := cos (turn R d k)-1
def vertical (R : ℝ) (d : V) (k : MeanZeroMode) := -sin (turn R d k)

theorem sideband (R : ℝ) (k : MeanZeroMode) (x d : V) :
    shape R k (x+d)-shape R k x =
      horizontal R d k*shape R k x + vertical R d k*shape R (mate k) x := by
  have hm : firstActive (mate k)=firstActive k := firstActive_neg k
  have hk := firstActive_nonzero k
  simp only [horizontal,vertical,turn,shape_read,hm,show (mate k).1= -k.1 from rfl,
    Pi.neg_apply,reverse_phase,Real.cos_neg,Real.sin_neg,smul_add,map_add,Real.cos_add,
    Real.sin_add]
  rcases lt_or_gt_of_ne hk with hs|hs
  · rw [if_neg hs.not_gt,if_neg hs.not_gt,if_pos (neg_pos.mpr hs)];ring
  · rw [if_pos hs,if_pos hs,if_neg (not_lt_of_ge (neg_nonpos.mpr hs.le))];ring

theorem turn_size {R : ℝ} (hr : 0<R) (d : V) (k : MeanZeroMode) :
    |turn R d k|≤latticeFrequency k*(‖d‖/R) := by
  rw [turn,←Real.norm_eq_abs]
  apply ((phaseLinear k).le_opNorm _).trans_eq
  rw [phaseLinear_norm,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,div_eq_inv_mul]

theorem horizontal_bound {R : ℝ} (hr : 0<R) (d : V) (k : MeanZeroMode) :
    |horizontal R d k|≤latticeFrequency k*(‖d‖/R) :=
  (cos_distance _).trans (turn_size hr d k)
theorem vertical_bound {R : ℝ} (hr : 0<R) (d : V) (k : MeanZeroMode) :
    |vertical R d k|≤latticeFrequency k*(‖d‖/R) := by
  rw [vertical,abs_neg]
  exact (Real.abs_sin_le_abs _).trans (turn_size hr d k)

end UV.SlabPhoton.Harmonics

end

