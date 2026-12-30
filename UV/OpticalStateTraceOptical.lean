import UV.OpticalStateTraceForm

/-! At both ends of the same optical trajectory the stationary radial and angular measure is the marginal law. Multiplication by the rest of a graph preserves the two endpoint factors. -/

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

theorem at_end (t : ℝ) :
    Measure.QuasiMeasurePreserving (M.endAt t) M.geometry stationary :=
  (show MeasurePreserving (M.endAt t) M.geometry stationary from
    ⟨M.end_m t,M.here t⟩).quasiMeasurePreserving

def residual (x : M.History) :=
  (M.decay:ℂ) * (M.hold x.1:ℂ) * M.stock l N x

theorem endpoint_eq (v w : State) (x : M.History) :
    M.kernelAt l N v w x =
    conj (v (M.endAt 0 x)) * residual M l N x * w (M.endAt M.T x) := by
  rw [kernelAt,amplitude,halfAmp,entrance_value,residual]
  ring

def vacuumEnds : Ends M.geometry (M.kernelAt l N) where
  left := M.endAt 0
  right := M.endAt M.T
  left_q := at_end M _
  right_q := at_end M _
  factor := residual M l N
  eq := endpoint_eq M l N
  int v w := by
    obtain ⟨D,_,h⟩ := M.denominator_bound l N
    exact (h v w).1

variable {M} (q : M.Shifting)

def graphEnds :
    Ends (M.polarLaw q.n q.fractions q.ν) (M.insertion l N q.F) where
  left := M.endAt 0 ∘ Prod.fst
  right := M.endAt M.T ∘ Prod.fst
  left_q := (at_end M _).comp Measure.quasiMeasurePreserving_fst
  right_q := (at_end M _).comp Measure.quasiMeasurePreserving_fst
  factor z := residual M l N z.1 * q.F (M.live z)
  eq v w z := by
    rw [insertion,endpoint_eq]
    simp only [Function.comp_apply]
    ring
  int v w := by
    obtain ⟨D,_,h⟩ := q.uniform l N
    exact (h v w).1

end UV.OpticalMoment.StateTrace
