import UV.OpticalStateTracePath
import UV.OpticalEndpointBulkJoint
import UV.OpticalEndpointSourceApplication

/-! Selecting a separate bulk or boundary line at each label keeps every remaining integration variable. The equality holds before integrating them out. -/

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

variable {M : Model} (q : M.Shifting) (a : Fin q.n → Bool) (l : ℤ) (N : ℕ)
  {d e : Preparation} {ρ : State →L[ℂ] State}

def bulkEnds : Ends (M.selected a q.fractions q.ν) (M.insertion l N q.F) :=
  let g := graphEnds l N q
  let h := M.chosen_le a q.fractions q.ν
  ⟨g.left,g.right,g.left_q.mono_left h.absolutelyContinuous,
    g.right_q.mono_left h.absolutelyContinuous,g.factor,g.eq,
    fun v w => (g.int v w).mono_measure h⟩

theorem bulk_shared (rd : Represents d.v ρ) (re : Represents e.v ρ) :
    Common (M.selected a q.fractions q.ν) (M.insertion l N q.F) d e ∧
      (q.actual a l N d).value = (q.actual a l N e).value := by
  obtain ⟨D,_,h⟩ := q.physical_order a l N
  have A := bulkEnds q a l N
  exact ⟨A.common (D := D) (fun v w => (h v w).2) rd re
    (q.actual_absolute a l N d) (q.actual_absolute a l N e),
    A.independent (D := D) (fun v w => (h v w).2) d e rd re
    (q.actual_absolute a l N d) (q.actual_absolute a l N e)⟩

theorem both_sources (w : Bool) (A D : M.SourceOrders) (n : ℕ)
    (rd : Represents d.v ρ) (re : Represents e.v ρ) :
    let f := normalized M.constitutive l N (M.withWeight w A) (M.withWeight w D)
    let g := fun t => logarithm (M.constitutive.vacuumGraphs l N t (M.withWeight w D))
    sum (f d n) = sum (f e n) ∧ sum (g d n) = sum (g e n) :=
  connected_eq M.constitutive l N rd re _ _ n

end UV.OpticalMoment.StateTrace
