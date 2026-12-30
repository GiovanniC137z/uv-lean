import UV.OpticalStateTraceRecurrence
import UV.OpticalStateTraceApproximation

/-! Coefficientwise stability after quotient and logarithm. The lower bound is needed at the limiting vacuum alone. -/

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

variable {I : Type} {f : Filter I} {s : I → Preparation} {d : Preparation}

theorem connected_limit (a : Approaches f s d) (M : Model) (l : ℤ) (N : ℕ)
    (A D : M.GraphOrders) (n : ℕ) :
    Tendsto (fun i => sum (normalized M l N A D (s i) n)) f
      (𝓝 (sum (normalized M l N A D d n))) ∧
    Tendsto (fun i => sum (logarithm (M.vacuumGraphs l N (s i) D) n)) f
      (𝓝 (sum (logarithm (M.vacuumGraphs l N d D) n))) := by
  have p := (M.angular_normalization l N d D).2.1
  have nz : sum (M.vacuumGraphs l N d D 0) ≠ 0 :=
    fun h => ne_of_gt p (congrArg Complex.re h)
  have v := vacuum_limit M l N a D
  exact ⟨division_limit nz (prepared_limit M l N a A) v n,log_limit nz v n⟩

end UV.OpticalMoment.StateTrace
