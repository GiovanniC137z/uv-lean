import UV.RelativisticFlightTowerJoint
import Mathlib.Data.Finset.Sort

/-! Normalized exterior words use increasing creation order and the same occupation sign as the elementary fermions. -/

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

def ket (A:J→H→L[ℂ]H) (u:H) (s:Finset J):H:=
  (s.sort (·≤·)).foldr (fun i v=>star (A i) v) u

theorem start:ket A u ∅=u:=by simp [ket]

theorem prepend (i:J) (s:Finset J) (h:∀ j∈s,i<j):ket A u (insert i s)=star (A i) (ket A u s):=by
  have y:i∉s:=fun g=>(h _ g).false
  rw [ket,Finset.sort_insert (·≤·) (fun j hj=>(h _ hj).le) y]
  rfl

theorem bottom (i:J) (s:Finset J) (h:∀ j∈s,i≤j):sg i s=1:=by
  have l:s.filter (fun j => j < i)=∅:=Finset.filter_eq_empty_iff.mpr fun j hj=>(h _ hj).not_gt
  simp [UV.ThermalPair.Occupation.sign,parity,l]

include a
theorem CAR.create (i:J) (s:Finset J) (h:i∉s):
    star (A i) (ket A u s)=sg i s • ket A u (insert i s):=by
  induction s using Finset.induction_on_min with
  | h0=>rw [bottom i ∅ (by simp),one_smul,prepend u _ _ (by simp)]
  | step j s p ih=>
    have b:i≠j:=fun f=>h (by simp [f])
    have r:j∉s:=fun f=>(p _ f).false
    rcases lt_or_gt_of_ne b with g|g
    · have z:∀ k∈insert j s,i<k:=by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl|k
        · exact g
        exact g.trans (p _ k)
      rw [bottom i _ (fun k hk=>(z k hk).le),one_smul,prepend u _ _ z]
    have z:∀ k∈insert i s,j<k:=by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|k
      · exact g
      exact p _ k
    have f:star (A i) (star (A j) (ket A u s))= -star (A j) (star (A i) (ket A u s)):=
      eq_neg_of_add_eq_zero_left (congrArg (fun B:H→L[ℂ]H=>B (ket A u s)) (a.both i j))
    have y:sg i (insert j s)= -sg i s:=by
      have l:=parity_toggle i j s
      simp [toggle,r,g] at l
      simp [UV.ThermalPair.Occupation.sign,l]
    rw [prepend u _ _ p,f,ih (fun c=>h (Finset.mem_insert_of_mem c)),map_smul,y,
      Finset.insert_comm,prepend u _ _ z,neg_smul]

end Model.Tower.Sea
end UV.OpticalMoment
