import UV.OpticalStateTracePath
import UV.OpticalEndpointBundleResult

/-! Both determinant insertions and flight insertions use the same endpoint projections. Only the scalar function of the trial changes. -/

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
  (G : M.Trial n → ℂ)

def trialKernel (F : M.Trial n → X → ℂ) (x y : State) (s : M.Trial n × X) :=
  M.diagonalWeight x y s.1 * G s.1 * F s.1 s.2

def trialEnds (i : ∀ x y, Integrable (trialKernel M G F x y) ((M.trialLaw n).prod μ)) :
    Ends ((M.trialLaw n).prod μ) (trialKernel M G F) where
  left := M.endAt 0 ∘ Prod.fst ∘ Prod.fst
  right := M.endAt M.T ∘ Prod.fst ∘ Prod.fst
  left_q := ((at_end M _).comp
    (show Measure.QuasiMeasurePreserving Prod.fst (M.trialLaw n) M.geometry from
      Measure.quasiMeasurePreserving_fst)).comp Measure.quasiMeasurePreserving_fst
  right_q := ((at_end M _).comp
    (show Measure.QuasiMeasurePreserving Prod.fst (M.trialLaw n) M.geometry from
      Measure.quasiMeasurePreserving_fst)).comp Measure.quasiMeasurePreserving_fst
  factor z := (M.decay:ℂ) * G z.1 * F z.1 z.2
  eq v w z := by
    rw [trialKernel,diagonalWeight]
    simp only [Function.comp_apply]
    ring
  int := i

end UV.OpticalMoment.StateTrace
