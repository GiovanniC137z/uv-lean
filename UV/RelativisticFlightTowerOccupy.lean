import UV.RelativisticFlightTowerWedge

/-! Exact creation and annihilation formulas and their range projections on every finite occupation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.ThermalPair.Smeared ContinuousLinearMap
namespace Model.Tower.Sea
variable {J H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open UV.ThermalPair.Occupation
local notation "sg" => UV.ThermalPair.Occupation.sign
variable [LinearOrder J] {A:J→H→L[ℂ]H} (a:CAR A) (u:H) (e:∀ i,A i u=0)

include a

theorem CAR.adjoin_one (i:J) (s:Finset J) (h:i∉s):
    ket A u (insert i s)=sg i s • star (A i) (ket A u s):=by
  rw [a.create u i s h,smul_smul,UV.ThermalPair.Occupation.sign_mul_self,one_smul]

theorem CAR.blocked (i:J) (s:Finset J) (h:i∈s):
    star (A i) (ket A u s)=0:=by
  have f:=a.adjoin_one u i (s.erase i) (Finset.notMem_erase _ _)
  rw [Finset.insert_erase h] at f
  rw [f,map_smul]
  have g:=a.switched (fun _=>true)
  have z:star (A i) (star (A i) (ket A u (s.erase i)))=0:=g.sq i _
  rw [z,smul_zero]

include e

theorem CAR.unused (i:J) (s:Finset J) (h:i∉s):
    A i (ket A u s)=0:=by
  induction s using Finset.induction_on with
  | empty=>rw [start,e]
  | @insert j s g ih=>
    rw [a.adjoin_one u j s g,map_smul,a.off _ _ (by rintro rfl;exact h (by simp)),
      ih (fun c=>h (Finset.mem_insert_of_mem c)),map_zero,neg_zero,smul_zero]

theorem CAR.erased (i:J) (s:Finset J) (h:i∈s):
    A i (ket A u s)=sg i s • ket A u (s.erase i):=by
  have f:=a.adjoin_one u i (s.erase i) (Finset.notMem_erase _ _)
  have g:=a.split i (ket A u (s.erase i))
  rw [a.unused u e _ _ (Finset.notMem_erase _ _),map_zero,zero_add] at g
  rw [Finset.insert_erase h,sign_erase_self] at f
  rw [f,map_smul,g]

theorem CAR.number (i:J) (s:Finset J):
    star (A i) (A i (ket A u s))=if i∈s then ket A u s else 0:=by
  split
  next h=>
    have f:=a.split i (ket A u s)
    rwa [a.blocked u i s h,map_zero,add_zero] at f
  next h=>rw [a.unused u e i s h,map_zero]

end Model.Tower.Sea
end UV.OpticalMoment
