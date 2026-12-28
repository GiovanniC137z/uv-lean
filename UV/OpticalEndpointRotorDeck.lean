import UV.OpticalEndpointRotorCell
import UV.OpticalEndpointSourceVolume
import UV.OpticalEndpointRotorTransfer

/-! Changing the lift by an integer triple reindexes the charged determinant on the cubic torus exactly. The nonzero photon covariances retain their old momentum. -/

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

open Rotor CircleClock

variable {L : ℝ} (hL : 0<L)

def box : Model := {M.constitutive with
  δ:=fun _=>2*π/L, d:=2*π/L, hd:=by positivity, gap:=fun _=>le_rfl}

def deck (n : Site) : Cell := fun i=>(n i:ℝ)

theorem cell_shift (x : Cell) (n : Site) :
    angleAt (x+deck n)=angleAt x+(2*π) • omegaTorusInteger n := by
  ext i
  simp [angleAt,deck,omegaTorusInteger,mul_add]

theorem box_shift (x : Cell) (n k : Site) :
    ((M.box hL).placed (Rotor.bias L (x+deck n))).charged k=
      ((M.box hL).placed (Rotor.bias L x)).charged (k+n) := by
  ext i
  simp [box,placed,charged,momentum,orderedTorusMomentum,Rotor.bias,angleAt,deck]
  ring

theorem deck_factor (x : Cell) (n k : Site) (p : M.Path) (φ : ℝ→ℂ) :
    ((M.box hL).placed (Rotor.bias L (x+deck n))).factor p φ k=
      ((M.box hL).placed (Rotor.bias L x)).factor p φ (k+n) := by
  unfold factor field
  rw [M.box_shift hL x n k]
  rfl

theorem deck_det (x : Cell) (n : Site) (p : M.Path) (φ : ℝ→ℂ) (N : ℕ) :
    ((M.box hL).placed (Rotor.bias L (x+deck n))).determinant N p φ=
      ((M.box hL).placed (Rotor.bias L x)).determinant N p φ := by
  unfold determinant
  simp_rw [M.deck_factor hL x n _ p φ]
  exact congrArg (·^N) ((Equiv.addRight n).tprod_eq _)

theorem deck_G (x : Cell) (n k : Site) (p : M.Path) (φ : ℝ→ℂ) :
    ((M.box hL).placed (Rotor.bias L (x+deck n))).G p φ k=
      ((M.box hL).placed (Rotor.bias L x)).G p φ (k+n) := by
  unfold G field
  rw [M.box_shift hL x n k]
  rfl

theorem deck_transfer (x : Cell) (n : Site) (q : M.History) (l : ℤ) (N : ℕ)
    (v w : State) :
    ((M.box hL).placed (Rotor.bias L (x+deck n))).kernelAt l N v w q=
      ((M.box hL).placed (Rotor.bias L x)).kernelAt l N v w q := by
  unfold kernelAt amplitude halfAmp stock relative
  rw [M.deck_det hL x n]
  rfl

end Model

end UV.OpticalMoment
