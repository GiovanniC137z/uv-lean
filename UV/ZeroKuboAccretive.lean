import UV.ContinueCompressedModesDeterminant
import Mathlib.Analysis.CStarAlgebra.Matrix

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
