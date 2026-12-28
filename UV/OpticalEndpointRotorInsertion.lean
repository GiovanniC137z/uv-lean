import UV.OpticalEndpointRotorReturn
import UV.OpticalEndpointRotorDeck
import UV.OpticalEndpointRotorOrders

/-! Pointwise identification of the contracted return on the physical boundary atom. Its two derivatives really are taken in a Cartesian unit direction and the closing inverse has the very same twist. -/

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
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary

open Rotor UV.FixedShell Clifford
variable {L : ℝ} (hL : 0<L)

include hL in
theorem paired_harmonic (w : Bool) (p : M.Path) (i : Fin 3)
    {s t : ℝ} (hs : s∈Icc 0 M.T) (ht : t∈Icc 0 M.T) (z : Modes4 1)
    (hz : (z 0).2=0) :
    M.rotorFields w (L^3) false oneEnd p s z*M.rotorFields w (L^3) true oneEnd p t z=
      if (z 0).1.1=0 then omegaRotorLine i i (L^3) s t (z 0).1.2 else 0 := by
  by_cases k : (z 0).1.1=0
  · simpa [rotorFields,oneEnd,rotorRead,harmonicRead,harmonic,wall,hz,k,
      M.clip_self hs,M.clip_self ht] using
      Rotor.contract (V:=L^3) (by positivity) i i s t (z 0).1.2
  simp [rotorFields,oneEnd,rotorRead,harmonicRead,harmonic,k]

def cartesianAxis (i : Fin 3) : Directions 2 := fun _=>⟨EuclideanSpace.single i 1,by simp⟩

theorem inserted_value (l : ℤ) (i : Fin 3) (a b : Slot)
    (q : M.Base (Aug (Cell × Unit)) 1 × ℝ × Site)
    (ht : q.2.1∈Icc 0 M.T) (hz : (q.1.2.2 0).2=0) :
    let p:=q.1.1
    let f:=M.shift l (M.shared q.1)
    let K:=M.placed (M.flatShift L q.1)
    let z:=(q.1.2.2 0).1
    let t:=q.2.1
    let k:=q.2.2
    (M.flatLoop hL l i a b).F q=f t*
      (spinEntry a b (mark (M.zoomSymbol M.spinSeed (p.val t)) (cartesianAxis i) (K.charged k))*
        (if z.1=0 then omegaRotorLine i i (L^3) t t z.2 else 0))*K.spinG p f k t t b a := by
  intro p f K z t k
  have e : FixedShell.shift (oneChord i _) q.1=0 := by
    simp [FixedShell.shift,oneChord,kick,rotorLeg]
  simp only [flatLoop,rotorContact,M.paired_harmonic hL false _ i ht ht _ hz,
    M.clip_self ht,e,add_zero]
  rfl

end Model

end UV.OpticalMoment
