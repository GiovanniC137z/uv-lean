import UV.OpticalStateTraceOptical
import UV.OpticalStateTraceDivision

/-! Independence of the optical vacuum, all signed graph values, the normalized source and the connected logarithm. The same column family is used across orders and in the denominator. -/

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

variable (M : Model) (l : ℤ) (N : ℕ)
  {ρ : State →L[ℂ] State} {d e : Preparation}

variable (rd : Represents d.v ρ) (re : Represents e.v ρ)
include rd re

theorem vacuum_eq :
    (M.angularVacuum l N d).value = (M.angularVacuum l N e).value := by
  obtain ⟨D,_,h⟩ := M.denominator_bound l N
  exact (vacuumEnds M l N).independent (D := D) (fun v w => (h v w).2) d e rd re
    (M.vacuum_trace l N d) (M.vacuum_trace l N e)

theorem graph_eq (q : M.Shifting) :
    (q.term l N d).value = (q.term l N e).value := by
  obtain ⟨D,_,h⟩ := q.uniform l N
  exact (graphEnds l N q).independent (D := D) (fun v w => (h v w).2) d e rd re
    (q.absolute l N d) (q.absolute l N e)

theorem prepared_eq (A : M.GraphOrders) (n : ℕ) :
    sum (M.preparedGraphs l N d A n) = sum (M.preparedGraphs l N e A n) := by
  simp only [sum,preparedGraphs,List.map_map]
  refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
  exact graph_eq M l N rd re q

theorem denominator_eq (D : M.GraphOrders) (n : ℕ) :
    sum (M.vacuumGraphs l N d D n) = sum (M.vacuumGraphs l N e D n) := by
  cases n with
  | zero => simp only [vacuumGraphs,sum,List.map_cons,List.map_nil,vacuum_eq M l N rd re]
  | succ n => exact prepared_eq M l N rd re D _

def normalized (M : Model) (l : ℤ) (N : ℕ) (A D : M.GraphOrders) (d : Preparation) :=
  let f := M.vacuumGraphs l N d D
  quotient (sum (f 0)) (M.preparedGraphs l N d A) f

theorem connected_eq (A D : M.GraphOrders) (n : ℕ) :
    sum (normalized M l N A D d n) = sum (normalized M l N A D e n) ∧
    sum (logarithm (M.vacuumGraphs l N d D) n) =
      sum (logarithm (M.vacuumGraphs l N e D) n) :=
  ⟨division_eq (prepared_eq M l N rd re A) (denominator_eq M l N rd re D) n,
    log_eq (denominator_eq M l N rd re D) n⟩

end UV.OpticalMoment.StateTrace
