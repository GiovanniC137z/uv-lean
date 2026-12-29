import UV.RelativisticFlightTowerTail

/-! A normalizable joint vacuum inside the original representation, obtained by removing the last finitely many occupied modes. -/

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

theorem CAR.last (s:Finset J) (u:H) (hu:u≠0) (e:∀ i,i∉s→A i u=0):
    ∃ w:H,w≠0 ∧ ∀ i,A i w=0:=by
  induction s using Finset.induction_on generalizing u with
  | empty=>exact ⟨u,hu,fun i=>e i (by simp)⟩
  | @insert i s _ ih=>
    by_cases h:A i u=0
    · apply ih u hu
      intro j hj
      by_cases y:j=i
      · exact y.symm ▸ h
      exact e j (by simp [y,hj])
    apply ih (A i u) h
    intro j hj
    by_cases y:j=i
    · subst j; exact a.sq i u
    rw [a.flip,e j (by simp [y,hj]),map_zero,neg_zero]

theorem CAR.vacuum (v:H) (n:‖v‖=1) (f:Summable (fun i=>‖A i v‖^2)):
    ∃ w:H,‖w‖=1 ∧ ∀ i,A i w=0:=by
  obtain ⟨s,u,h,e⟩:=a.beyond v n f
  obtain ⟨w,g,t⟩:=a.last s u h e
  refine ⟨((‖w‖⁻¹:ℝ):ℂ) • w,by simp [norm_smul,g],?_⟩
  intro i
  rw [map_smul,t,smul_zero]

end Model.Tower.Sea
end UV.OpticalMoment
