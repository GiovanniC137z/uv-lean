import UV.OpticalStateTraceTrial
import UV.RelativisticFlightSeaResult

/-! Any admissible flight insertion has the same signed density after summing the columns of the normal preparation. -/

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

open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.Flight
open Hopping Hopping.Window Gap Magnetic AllStrength SlabKernel
open UV.FixedShell

variable (M : Model) {n : ℕ} {X : Type} [MeasurableSpace X]
  {μ : Measure X} [SFinite μ] {F : M.Trial n → X → ℂ}
  (B : M.FlightWeight n)
  {R₀ : M.Path → ℝ} (a : M.Affordable R₀) (j : M.JointPiece R₀ μ F)
  {d e : Preparation} {ρ : State →L[ℂ] State}

def flightEnds :
    Ends ((M.trialLaw n).prod μ) (M.flightInsertion B F) := by
  refine trialEnds M (μ := μ) (F := F) B.pref ?_
  obtain ⟨D,_,h⟩ := M.flight_uniform a B.rate
  exact fun v w => (h B rfl μ j v w).1

include a j in
theorem flight_shared (rd : Represents d.v ρ) (re : Represents e.v ρ) :
    Common ((M.trialLaw n).prod μ) (M.flightInsertion B F) d e ∧
      (M.flightNumerator B d μ F).value = (M.flightNumerator B e μ F).value := by
  obtain ⟨D,_,h⟩ := M.flight_uniform a B.rate
  have A := flightEnds M B a j
  exact ⟨A.common (D := D) (fun v w => (h B rfl μ j v w).2) rd re
    (M.flight_good B a j d) (M.flight_good B a j e),
    A.independent (D := D) (fun v w => (h B rfl μ j v w).2) d e rd re
    (M.flight_good B a j d) (M.flight_good B a j e)⟩

end UV.OpticalMoment.StateTrace
