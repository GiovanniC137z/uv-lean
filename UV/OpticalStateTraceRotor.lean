import UV.OpticalStateTracePath
import UV.OpticalEndpointRotorResult

/-! The dynamical Maxwell zero modes are kept inside the graph integral. Reducing to the prescribed photon types only restricts the measure, so both normal endpoint laws still preserve null sets. -/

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
  {d e : Preparation} {ρ : State →L[ℂ] State}

def rotorEnds (q : M.RotorGraph) : Ends q.measure (q.density L l N) where
  left := M.endAt 0 ∘ Prod.fst
  right := M.endAt M.T ∘ Prod.fst
  left_q := ((at_end M _).comp Measure.quasiMeasurePreserving_fst).mono_left
    (M.chosen_le (fun _ : Fin q.n => false) (cube.prod q.μ) q.ν).absolutelyContinuous
  right_q := ((at_end M _).comp Measure.quasiMeasurePreserving_fst).mono_left
    (M.chosen_le (fun _ : Fin q.n => false) (cube.prod q.μ) q.ν).absolutelyContinuous
  factor z := residual (M.placed (Rotor.bias L z.2.1.1)) l N z.1 * q.F (M.live z)
  eq v w z := by
    rw [RotorGraph.density,twisted,endpoint_eq]
    simp only [Function.comp_apply]
    rw [mul_assoc _ _ (q.F _),mul_comm (w _) (q.F _)]
    simp only [mul_assoc]
    rfl
  int v w := by
    obtain ⟨D,_,h⟩ := q.bound L l N
    exact (h v w).1

variable (rd : Represents d.v ρ) (re : Represents e.v ρ)
include rd re

theorem rotor_shared (q : M.RotorGraph) :
    Common q.measure (q.density L l N) d e ∧
      (q.prepared L l N d).value = (q.prepared L l N e).value := by
  obtain ⟨D,_,h⟩ := q.bound L l N
  have A := rotorEnds M L l N q
  exact ⟨A.common (D := D) (fun v w => (h v w).2) rd re
    (q.trace_integrable L l N d) (q.trace_integrable L l N e),
    A.independent (D := D) (fun v w => (h v w).2) d e rd re
    (q.trace_integrable L l N d) (q.trace_integrable L l N e)⟩

theorem rotor_vacuum :
    (M.rotorVacuum L l N d).value = (M.rotorVacuum L l N e).value := by
  rw [(M.rotor_average L l N d).2,(M.rotor_average L l N e).2]
  exact integral_congr_ae (.of_forall fun _ => vacuum_eq _ l N rd re)

end UV.OpticalMoment.StateTrace
