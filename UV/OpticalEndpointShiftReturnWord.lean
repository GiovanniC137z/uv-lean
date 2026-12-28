import UV.OpticalEndpointShiftStack

/-! Exact mode-changing transfer for the marked angular record and all the unmarked returns. A closed cycle is neutral only in its final displacement. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model false)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Product.Ports
variable {d n:ℕ}
def sewnReturn (p:M.Path) (z:Cycle) (y:ℝ) :=
  M.cycleOut p z y*M.cycleBack p z y
def movingReturn (q:M.History) (l:ℤ) (z:Cycle) (y:ℝ) :=
  M.returnAt (M.field q.1 (M.shift l q) z.2.2.1) z.1 z.2.1 z.2.2.2 y

theorem stationary_return (p:M.Path) (z:Cycle) (y:ℝ) :
    M.sewnReturn p z y=M.returnAt (M.vHop p z.2.2.1) z.1 z.2.1 z.2.2.2 y := rfl

theorem closed_shift (p:M.Path) (u:Moves) (z:Rings n) (y:Plane (d+n))
    (h:(∏ i,M.sewnReturn p (z i) (y (Fin.natAdd d i)))≠0) :
    totalShift (activeMoves u z y)=totalShift u := by
  rw [activeMoves,cascade_total,stack_total]
  suffices (∑ i,totalShift (cycleMoves (z i) (y (Fin.natAdd d i))))=0 by rw [this,add_zero]
  apply Finset.sum_eq_zero
  intro i hi
  refine M.cycle_neutral (M.vHop p (z i).2.2.1) _ _ ?_
  exact (Finset.prod_ne_zero_iff.mp h _ hi)

theorem activated (q:M.History) (l:ℤ) (u:Moves) (z:Rings n) (y:Plane (d+n)) :
    M.markPhase l q u*(∏ i,M.movingReturn q l (z i) (y (Fin.natAdd d i)))=
      M.markPhase l q (activeMoves u z y) *
        ∏ i,M.sewnReturn q.1 (z i) (y (Fin.natAdd d i)) := by
  simp only [movingReturn,M.actual_return,activeMoves,M.cascade_phase,M.stack_phase,
    sewnReturn,Finset.prod_mul_distrib]
  ring

theorem complete_history (p:M.Path) (D:BundleGap) (k:D.Sector) (θ:Theta)
    (u:Moves) (z:Rings n) (y:Plane (d+n)) :
    (∫ v,M.winding (D.freq k.val) (M.plant p v θ) *
      (M.markPhase D.jump (M.plant p v θ) u *
        ∏ i,M.movingReturn (M.plant p v θ) D.jump (z i) (y (Fin.natAdd d i))) ∂noise) =
    fourier (D.jump*totalShift u) θ*(M.penalty D p*M.historyWeight D k p (activeMoves u z y):ℝ)*
      ∏ i,M.sewnReturn p (z i) (y (Fin.natAdd d i)) := by
  let a:=activeMoves u z y
  let c:=∏ i,M.sewnReturn p (z i) (y (Fin.natAdd d i))
  simp_rw [M.activated]
  change (∫ v,M.winding (D.freq k.val) (M.plant p v θ)*
    (M.markPhase D.jump (M.plant p v θ) a*c) ∂noise)=_
  simp_rw [←mul_assoc,integral_mul_const]
  have h: (∫ v,M.winding (D.freq k.val) (M.plant p v θ)*
      M.markPhase D.jump (M.plant p v θ) a ∂noise)=
    fourier (D.jump*totalShift a) θ*(M.penalty D p*M.historyWeight D k p a:ℝ) :=
    M.history_realized D k p a θ
  rw [h]
  by_cases e:c=0
  · change _*c=_*c
    rw [e,mul_zero,mul_zero]
  · rw [show totalShift a=totalShift u from M.closed_shift p u z y e]

end Model

end UV.OpticalMoment
