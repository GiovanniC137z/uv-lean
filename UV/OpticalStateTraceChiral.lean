import UV.OpticalStateTraceValues
import UV.OpticalEndpointWeylResult

/-! In the shifting case the same physical response is recovered even when both the presentation of the chiral block and the columns of the density change. -/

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

variable (M : Model) {L R R' : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R]
  [NormedAddCommGroup R'] [InnerProductSpace ℂ R']
  {d e : Preparation} {ρ : State →L[ℂ] State}

theorem chiral_eq (rd : Represents d.v ρ) (re : Represents e.v ρ)
    (U : L ≃ₗᵢ[ℂ] R) (V : L ≃ₗᵢ[ℂ] R') (l : ℤ) (N : ℕ)
    (A D : M.ChangingOrders L) (n : ℕ) :
    let a := M.carryShifts U A
    let b := M.carryShifts V A
    let c := M.carryShifts U D
    let f := M.carryShifts V D
    sum (M.preparedGraphs l N d a n) = sum (M.preparedGraphs l N e b n) ∧
      sum (M.vacuumGraphs l N d c n) = sum (M.vacuumGraphs l N e f n) ∧
      sum (normalized M l N a c d n) = sum (normalized M l N b f e n) ∧
      sum (logarithm (M.vacuumGraphs l N d c) n) =
        sum (logarithm (M.vacuumGraphs l N e f) n) := by
  simp only [shifting_eq]
  exact ⟨prepared_eq M l N rd re _ n,denominator_eq M l N rd re _ n,
    connected_eq M l N rd re _ _ n⟩

end UV.OpticalMoment.StateTrace
