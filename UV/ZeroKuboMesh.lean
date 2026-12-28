import UV.ZeroKuboSandwiched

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
