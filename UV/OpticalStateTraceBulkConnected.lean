import UV.OpticalStateTraceBulk
import UV.OpticalEndpointBulkResult

/-! The boundary choice and the photon type at each label are held fixed while the normal state is refactored. -/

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

open UV.SectorPlane UV.NeutralTipPair

variable (M : Model) (w : Bool) (l : ℤ) (N : ℕ)
  {ρ : State →L[ℂ] State} {d e : Preparation}

variable (rd : Represents d.v ρ) (re : Represents e.v ρ)
include rd re

theorem bulk_prepared_eq (A : M.MeasuredOrders) (n : ℕ) :
    sum (M.readings w l N d A n) = sum (M.readings w l N e A n) := by
  simp only [sum,readings,List.map_map]
  refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
  exact (bulk_shared (q.source.applyWeight w) q.bulk l N rd re).2

theorem bulk_denominator_eq (D : M.MeasuredOrders) (n : ℕ) :
    sum (M.ground w l N d D n) = sum (M.ground w l N e D n) := by
  cases n with
  | zero => simp only [ground,sum,List.map_cons,List.map_nil,vacuum_eq M.constitutive l N rd re]
  | succ n => exact bulk_prepared_eq M w l N rd re D _

def bulk_normalized (M : Model) (w : Bool) (l : ℤ) (N : ℕ) (A D : M.MeasuredOrders) (d : Preparation) :=
  let f := M.ground w l N d D
  quotient (sum (f 0)) (M.readings w l N d A) f

theorem bulk_connected_eq (A D : M.MeasuredOrders) (n : ℕ) :
    sum (bulk_normalized M w l N A D d n) = sum (bulk_normalized M w l N A D e n) ∧
    sum (logarithm (M.ground w l N d D) n) =
      sum (logarithm (M.ground w l N e D) n) :=
  ⟨division_eq (bulk_prepared_eq M w l N rd re A) (bulk_denominator_eq M w l N rd re D) n,
    log_eq (bulk_denominator_eq M w l N rd re D) n⟩

end UV.OpticalMoment.StateTrace
