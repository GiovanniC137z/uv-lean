import UV.ZeroKuboRadial
import UV.ZeroKuboSchur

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
