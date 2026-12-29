import UV.RelativisticFlightTowerOccupy

/-! Every finite band word has unit norm. Distinct occupations are orthogonal by a single differing projection. -/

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

include a e
theorem CAR.word_norm (n:‖u‖=1) (s:Finset J):‖ket A u s‖=1:=by
  induction s using Finset.induction_on with
  | empty=>rw [start,n]
  | @insert i s h ih=>
    have b:=a.drop i (ket A u (insert i s))
    rw [clearSlot,a.number u e,if_pos (Finset.mem_insert_self ..),sub_self,norm_zero,
      a.erased u e _ _ (Finset.mem_insert_self ..),Finset.erase_insert h,norm_smul,ih] at b
    have k:‖sg i (insert i s)‖=1:=by simp [UV.ThermalPair.Occupation.sign]
    rw [k] at b
    nlinarith [norm_nonneg (ket A u (insert i s))]

theorem CAR.apart (s t:Finset J) (h:s≠t):⟪ket A u s,ket A u t⟫=0:=by
  by_contra f
  apply h
  ext i
  have p:⟪star (A i) (A i (ket A u s)),ket A u t⟫=⟪ket A u s,star (A i) (A i (ket A u t))⟫:=by
    rw [star_eq_adjoint,adjoint_inner_left,adjoint_inner_right]
  rw [a.number u e,a.number u e] at p
  by_cases y:i∈s <;> by_cases z:i∈t
  · exact iff_of_true y z
  · rw [if_pos y,if_neg z,inner_zero_right] at p
    exact (f p).elim
  · rw [if_neg y,if_pos z,inner_zero_left] at p
    exact (f p.symm).elim
  exact iff_of_false y z

theorem CAR.words (n:‖u‖=1):Orthonormal ℂ (ket A u):=by
  refine ⟨a.word_norm u e n,fun _ _ h=>a.apart u e _ _ h⟩

end Model.Tower.Sea
end UV.OpticalMoment
