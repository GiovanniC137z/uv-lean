import UV.OpticalStateTracePath
import UV.OpticalEndpointBundleResult

/-! The stationary endpoint argument applies to the flat-twist vacuum with the determinant left in place. -/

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

open AllStrength Magnetic UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
open scoped Classical

variable (M : Model) (S : Static)
  {d e : Preparation} {ρ : State →L[ℂ] State}

def neutralEnds : Ends M.neutralLaw (M.neutralForm S) where
  left := M.endAt 0 ∘ Prod.fst
  right := M.endAt M.T ∘ Prod.fst
  left_q := (at_end M _).comp Measure.quasiMeasurePreserving_fst
  right_q := (at_end M _).comp Measure.quasiMeasurePreserving_fst
  factor z := (M.decay:ℂ) * (M.hold z.1.1:ℂ) * M.flatDet S z.1 z.2
  eq v w z := by
    rw [neutralForm,flatForm,flatAmp,entrance_value]
    simp only [Function.comp_apply]
    ring
  int v w := by
    obtain ⟨D,_,h⟩ := M.neutral_bound S
    exact (h v w).1

theorem neutral_shared (rd : Represents d.v ρ) (re : Represents e.v ρ) :
    Common M.neutralLaw (M.neutralForm S) d e ∧
      (M.neutralVacuum S d).value = (M.neutralVacuum S e).value := by
  obtain ⟨D,_,h⟩ := M.neutral_bound S
  have A := neutralEnds M S
  exact ⟨A.common (D := D) (fun v w => (h v w).2) rd re
    (M.neutral_good S d) (M.neutral_good S e),
    A.independent (D := D) (fun v w => (h v w).2) d e rd re
    (M.neutral_good S d) (M.neutral_good S e)⟩

end UV.OpticalMoment.StateTrace
