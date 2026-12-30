import UV.OpticalStateTraceRotor
import UV.OpticalEndpointRotorConnected

/-! State invariance survives the rotor vacuum division and connected logarithm. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.OpticalMoment.StateTrace

set_option maxHeartbeats 1500000

open UV.WilsonForm.AngularVacuum UV.ThermalPair.Duhamel UV.OpticalMoment.Model
open scoped ComplexInnerProductSpace

open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.MovingChargedDepth
open Product CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff

open UV.SectorPlane UV.NeutralTipPair Rotor

variable (M : Model) (L : ℝ) (l : ℤ) (N : ℕ)
  {ρ : State →L[ℂ] State} {d e : Preparation}

variable (rd : Represents d.v ρ) (re : Represents e.v ρ)
include rd re

theorem rotor_prepared_eq (A : M.RotorOrders) (n : ℕ) :
    sum (M.rotorCoefficients L l N d A n) = sum (M.rotorCoefficients L l N e A n) := by
  simp only [sum,rotorCoefficients,List.map_map]
  refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
  exact (rotor_shared M L l N rd re q).2

theorem rotor_denominator_eq (D : M.RotorOrders) (n : ℕ) :
    sum (M.rotorOrders L l N d D n) = sum (M.rotorOrders L l N e D n) := by
  cases n with
  | zero => simp only [rotorOrders,sum,List.map_cons,List.map_nil,rotor_vacuum M L l N rd re]
  | succ n => exact rotor_prepared_eq M L l N rd re D _

def rotor_normalized (M : Model) (L : ℝ) (l : ℤ) (N : ℕ) (A D : M.RotorOrders) (d : Preparation) :=
  let f := M.rotorOrders L l N d D
  quotient (sum (f 0)) (M.rotorCoefficients L l N d A) f

theorem rotor_connected_eq (A D : M.RotorOrders) (n : ℕ) :
    sum (rotor_normalized M L l N A D d n) = sum (rotor_normalized M L l N A D e n) ∧
    sum (logarithm (M.rotorOrders L l N d D) n) =
      sum (logarithm (M.rotorOrders L l N e D) n) :=
  ⟨division_eq (rotor_prepared_eq M L l N rd re A) (rotor_denominator_eq M L l N rd re D) n,
    log_eq (rotor_denominator_eq M L l N rd re D) n⟩

end UV.OpticalMoment.StateTrace
