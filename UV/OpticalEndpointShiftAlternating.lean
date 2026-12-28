import UV.OpticalEndpointShiftConcatenate
import UV.OpticalEndpointShiftCycle

/-! Charge-changing factors in the actual directed resolvent. Signs alternate along the propagator even when the chronological order of times is different. -/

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

def orientation (i:Bool) : ℤ := if i then -1 else 1
def direction (i:Bool) : ℕ→ℤ
  | 0=>orientation i
  | n+1=>direction (!i) n

def listMoves (i:Bool) (z:Tape) : Moves := (z.1,direction i,z.2)

theorem flip_factor (i:Bool) (l:ℤ) (q:M.History) (t:ℝ) (x:ℂ) :
    flipEntry i (x*M.shift l q t)=flipEntry i x*M.shift (l*orientation i) q t := by
  cases i
  · simp [flipEntry,orientation]
  · simp [flipEntry,orientation,shift]

theorem string_factor (w:ℝ→ℂ) (l:ℤ) (q:M.History) (n:ℕ) (x:Fin n→ℝ)
    (i j:Bool) (s t:ℝ) :
    M.rawString (fun u=>w u*M.shift l q u) j s n x i t =
      M.rawString w j s n x i t * ∏ a:Fin n,M.shift (l*direction i a.val) q (x a) := by
  induction n generalizing i t with
  | zero=>simp [rawString]
  | succ n ih=>
    rw [rawString,rawString,M.flip_factor,ih,Fin.prod_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,direction,Function.comp_apply]
    ring

theorem tape_factor (w:ℝ→ℂ) (l:ℤ) (q:M.History) (z:Tape)
    (i j:Bool) (s t:ℝ) :
    M.paidHops (fun u=>w u*M.shift l q u) i j t s z =
      M.paidHops w i j t s z*M.markPhase l q (listMoves i z) := by
  rw [paidHops,paidHops,hops,hops,M.string_factor,div_mul_eq_mul_div]
  simp only [markPhase,listMoves,increments,jumpTimes,M.clip_shift,timesAt]

theorem drive_shift (l:ℤ) (q:M.History) (k:Site) :
    M.field q.1 (M.shift l q) k = fun t=>M.vHop q.1 k t*M.shift l q t := by
  funext t
  simp only [vHop,field,drive,mul_one]

theorem scalar_neumann (hb:M.E.b=0) (small:2*|M.g|<M.m) (l:ℤ) (q:M.History) (k:Site)
    (i j:Bool) {s t:ℝ} (hs:s∈Icc 0 M.T) (ht:t∈Icc 0 M.T)
    (h:t≠s ∨ i≠j ∨ i=true) :
    HasSum (fun n=>M.jet (M.field q.1 (M.shift l q) k) j s n i t)
      (M.G q.1 (M.shift l q) k i j t s) :=
  M.neumann_exact (M.drive_c _ _ (M.shift_c ..))
    (M.scalar_price hb _ _ (M.shift_unit l q)) small j hs i ht h

end Model

end UV.OpticalMoment
