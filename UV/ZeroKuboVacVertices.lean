import UV.ZeroKuboVacLine
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Physical vertices, one independent winding label on each spatial hop and signed carrier intervals. Displacements are always oriented from a vertex to its successor. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


def winding : Wind ≃ TwoBandWinding where
  toFun w := (w 0,w 1,w 2)
  invFun := twoBandWindingVector
  left_inv w := by ext i;fin_cases i <;> rfl
  right_inv _ := rfl

def lifts (R : ℝ) : Wind →+ Step where
  toFun := lift R
  map_zero' := by ext i <;> simp [lift,orderedHopLattice]
  map_add' := by intro i j;ext l <;> simp [lift,orderedHopLattice,mul_add]

theorem lift_coe (R : ℝ) (w : Wind) : lifts R w=(0,wind R (winding w)) := by
  apply Prod.ext
  · rfl
  ext i
  fin_cases i <;> rfl

theorem lift_snd (R : ℝ) (w : Wind) : (lift R w).2=wind R (winding w) :=
  congrArg Prod.snd (lift_coe R w)

variable {n : ℕ}
def cycle (R : ℝ) (w : Fin n → Wind) (v : Walk n) : Walk n :=
  fun j => v (finRotate n j)-v j + lifts R (w j)

theorem cycle_cont (R : ℝ) (w : Fin n → Wind) :
    Continuous (cycle R w) := by unfold cycle;fun_prop

theorem cycle_step (R : ℝ) (w : Fin n → Wind) (v : Walk n) (j : Fin n) :
    cycle R w v j = twoBandForwardStep (side R) (side R) (side R)
      (winding (w j)) (v j) (v (finRotate n j)) := by
  rw [cycle,lift_coe]
  exact Prod.ext (add_zero _) rfl

theorem cycle_closed (R : ℝ) (w : Fin n → Wind) (v : Walk n) :
    closed R (∑ j,w j) (cycle R w v) := by
  simp only [closed,cycle,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [Equiv.sum_comp (finRotate n) v,sub_self,zero_add,←map_sum]
  rfl

theorem rotate_cast (j : Fin n) : finRotate (n+1) j.castSucc=j.succ :=
  finRotate_of_lt j.isLt

variable (R : ℝ) (w : Fin (n+1) → Wind) (v : Walk (n+1))
theorem at_vertex (i : Fin (n+1)) :
    ∃ h : Wind,v 0+beginStep (cycle R w v) i=v i+lifts R h := by
  induction i using Fin.induction with
  | zero =>
    exact ⟨0,by simp [beginStep,origin_zero]⟩
  | succ i ih =>
    obtain ⟨h,hh⟩ := ih
    refine ⟨h+w i.castSucc,?_⟩
    have hstep : beginStep (cycle R w v) i.succ =
        beginStep (cycle R w v) i.castSucc + cycle R w v i.castSucc :=
      origin_succ _ i.castSucc
    rw [hstep,←add_assoc,hh,map_add,cycle,rotate_cast]
    abel

theorem coordinates (i : Fin (n+1)) :
    (v 0).1 + (beginStep (cycle R w v) i).1 = (v i).1 ∧
    (v 0).1 + (endStep (cycle R w v) i).1 = (v (finRotate _ i)).1 ∧
    ∃ h,(v 0).2+(beginStep (cycle R w v) i).2=(v i).2+wind R h := by
  obtain ⟨h,hh⟩ := at_vertex R w v i
  rw [lift_coe] at hh
  have ht := congrArg Prod.fst hh
  simp only [Prod.fst_add,add_zero] at ht
  refine ⟨ht,?_,winding h,congrArg Prod.snd hh⟩
  rw [endStep,origin_succ,Prod.fst_add,←add_assoc,show
    (v 0).1+(origin (cycle R w v) i.val).1 = (v i).1 from ht,cycle,lift_coe]
  simp

end UV.SlabPhoton.Vacuum
