import UV.OpticalEndpointShiftAlternating
import UV.OpticalEndpointShiftRingCuts

/-! On the time diagonal the closed cycle is the alternating charged word. The integer shifts of a nonzero cycle sum to zero even when it crosses another cycle in time. -/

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


open Hopping

def cycleMoves (u:Cycle) (y:ℝ) : Moves :=
  cascade (oneMove (orientation u.1) y)
    (cascade (oneMove (orientation (!u.1)) u.2.1) (listMoves u.1 u.2.2.2))

def returnAt (w:ℝ→ℂ) (i:Bool) (t:ℝ) (z:Tape) (y:ℝ) :=
  flipEntry i (w y)*M.bareSlot (!i) y t*(flipEntry (!i) (w t)*M.paidHops w i i t y z)

theorem actual_return (l:ℤ) (q:M.History) (u:Cycle) (y:ℝ) :
    M.returnAt (M.field q.1 (M.shift l q) u.2.2.1) u.1 u.2.1 u.2.2.2 y =
      M.cycleOut q.1 u y*M.cycleBack q.1 u y*M.markPhase l q (cycleMoves u y) := by
  rw [returnAt,M.drive_shift,M.flip_factor,M.flip_factor,M.tape_factor,cycleMoves,
    M.cascade_phase,M.cascade_phase,M.single_phase,M.single_phase,cycleOut,cycleBack]
  ring

def occupancy (i:Bool) : ℤ := if i then 0 else 1
theorem charge_step (i:Bool) : orientation i+occupancy (!i)=occupancy i := by
  cases i <;> norm_num [orientation,occupancy]

theorem string_transfer (w:ℝ→ℂ) (n:ℕ) (x:Fin n→ℝ) (i j:Bool) (s t:ℝ)
    (h:M.rawString w j s n x i t≠0) :
    (∑ a:Fin n,direction i a.val)=occupancy i-occupancy j := by
  induction n generalizing i t with
  | zero=>
    rw [rawString] at h
    split at h
    · subst i;simp
    · contradiction
  | succ n ih=>
    rw [rawString] at h
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,direction]
    rw [ih _ _ _ (right_ne_zero_of_mul h)]
    linarith [charge_step i]

theorem cycle_neutral (w:ℝ→ℂ) (u:Cycle) (y:ℝ)
    (h:M.returnAt w u.1 u.2.1 u.2.2.2 y≠0) : totalShift (cycleMoves u y)=0 := by
  have g:=right_ne_zero_of_mul (right_ne_zero_of_mul h)
  have b:=M.string_transfer w u.2.2.2.1 (timesAt u.2.2.2.1 u.2.2.2.2) u.1 u.1 y u.2.1
    (by intro e;apply g;rw [paidHops,hops,e,zero_div])
  have a:totalShift (listMoves u.1 u.2.2.2)=0:=b.trans (sub_self _)
  rw [cycleMoves,cascade_total,cascade_total,a]
  simp only [totalShift,increments,oneMove,Fintype.sum_unique,add_zero]
  cases u.1 <;> norm_num [orientation]

end Model

end UV.OpticalMoment
