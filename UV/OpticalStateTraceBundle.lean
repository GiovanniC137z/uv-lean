import UV.OpticalStateTraceNeutral
import UV.OpticalStateTraceTrial

/-! The two normal evaluations for a magnetic insertion are read from the history projection. The remaining factor may depend on every magnetic, photon and test variable. -/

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

variable (M : Model) {n : ℕ} {X : Type} [MeasurableSpace X]
  {μ : Measure X} [SFinite μ] {F : M.Trial n → X → ℂ}
  {I : Type} [Countable I] [DecidableEq I] (b : M.CarrierBasis I) (B : M.LiftData n)
  {R₀ : M.Path → ℝ} (a : M.Affordable R₀) (j : M.JointPiece R₀ μ F)
  {d e : Preparation} {ρ : State →L[ℂ] State}

def bundleEnds :
    Ends ((M.trialLaw n).prod μ) (M.insertionValue b B F) := by
  refine trialEnds M (μ := μ) (F := F) (fun z => (M.offTerms (B.bare.entry z) M.meshLaw b).det) ?_
  obtain ⟨D,_,h⟩ := M.magnetic_uniform a (M.determinantRate B)
  exact fun v w => (h b B rfl μ j v w).1

include a j in
theorem bundle_shared (rd : Represents d.v ρ) (re : Represents e.v ρ) :
    Common ((M.trialLaw n).prod μ) (M.insertionValue b B F) d e ∧
      (M.numerator b B d μ F).value = (M.numerator b B e μ F).value := by
  obtain ⟨D,_,h⟩ := M.magnetic_uniform a (M.determinantRate B)
  have A := bundleEnds M b B a j
  exact ⟨A.common (D := D) (fun v w => (h b B rfl μ j v w).2) rd re
    (M.numerator_good b B a j d) (M.numerator_good b B a j e),
    A.independent (D := D) (fun v w => (h b B rfl μ j v w).2) d e rd re
    (M.numerator_good b B a j d) (M.numerator_good b B a j e)⟩

end UV.OpticalMoment.StateTrace
