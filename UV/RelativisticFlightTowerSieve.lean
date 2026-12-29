import UV.RelativisticFlightTowerEmpty

/-! Finite simultaneous empty projections cost at most the sum of the initial occupations, with no independence hypothesis. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.ThermalPair.Smeared ContinuousLinearMap
namespace Model.Tower.Sea
variable {J H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [DecidableEq J] {A:J→H→L[ℂ]H} (a:CAR A)
include a

theorem CAR.sieve (s:Finset J) (v:H):∃ w:H,(∀ i∈s,A i w=0) ∧
    (∀ z:H,(∀ i∈s,A i z=0)→⟪z,w⟫=⟪z,v⟫) ∧
    ‖v‖^2-∑ i∈s,‖A i v‖^2≤‖w‖^2:=by
  induction s using Finset.induction_on generalizing v with
  | empty=>exact ⟨v,by simp,fun _ _=>rfl,by simp⟩
  | @insert i s hi ih=>
    obtain ⟨w,e,t,b⟩:=ih (clearSlot A i v)
    have c (j:J) (hj:j∈s):A j (star (A i) (A i w))=0:=by
      rw [a.off j i (by rintro rfl;exact hi hj),a.flip,e j hj,map_zero,
        neg_zero,map_zero,neg_zero]
    have z:A i w=0:=by
      have g:=t _ c
      rw [star_eq_adjoint,adjoint_inner_left,adjoint_inner_left,a.cleared,
        inner_zero_right] at g
      exact inner_self_eq_zero.mp g
    refine ⟨w,?_,?_,?_⟩
    · intro j h
      rcases Finset.mem_insert.mp h with rfl|p
      · exact z
      exact e j p
    · intro y hy
      have p:=hy i (Finset.mem_insert_self ..)
      have q:=fun j hj=>hy j (Finset.mem_insert_of_mem hj)
      rw [t _ q,CAR.empty_inner i _ _ p]
    rw [Finset.sum_insert hi,add_comm,←sub_sub,sub_right_comm]
    rw [a.drop] at b
    exact le_trans (sub_le_sub_left (Finset.sum_le_sum fun j hj=>a.less i j
      (by rintro rfl;exact hi hj) v) _) b

end Model.Tower.Sea
end UV.OpticalMoment
