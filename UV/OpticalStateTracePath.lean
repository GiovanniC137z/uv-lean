import UV.OpticalStateTraceMarginal
import UV.OpticalStateTraceResult

/-! A common absolutely convergent signed kernel for any two preparations of the same density. Equality holds almost everywhere in all shared coordinates, after summing just the column index. -/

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

variable {Z : Type} [MeasurableSpace Z]
  {ρ : State →L[ℂ] State} {d e : Preparation}

def Common (μ : Measure Z) (F : State → State → Z → ℂ) (d e : Preparation) :=
  ∃ g : Z → ℂ, Integrable g μ ∧ ∀ᵐ z ∂μ,
    (Summable (fun i => ‖F (d.v i) (d.v i) z‖) ∧
      HasSum (fun i => F (d.v i) (d.v i) z) (g z)) ∧
    (Summable (fun i => ‖F (e.v i) (e.v i) z‖) ∧
      HasSum (fun i => F (e.v i) (e.v i) z) (g z))

theorem Ends.common {μ : Measure Z} [SFinite μ]
    {F : State → State → Z → ℂ} (A : Ends μ F) {D : ℝ}
    (h : ∀ v w, (∫ z, ‖F v w z‖ ∂μ) ≤ ‖v‖ * (D*‖w‖))
    (rd : Represents d.v ρ) (re : Represents e.v ρ)
    (hd : Integrable (d.folded F) (Measure.count.prod μ))
    (he : Integrable (e.folded F) (Measure.count.prod μ)) :
    Common μ F d e := by
  refine ⟨Ends.kernel d F,hd.integral_prod_right,?_⟩
  filter_upwards [Ends.sums hd,Ends.sums he,A.same_kernel h rd re hd he] with z u v eq
  exact ⟨u,v.1,eq.symm ▸ v.2⟩

variable (M : Model) (l : ℤ) (N : ℕ)

theorem common_vacuum (rd : Represents d.v ρ) (re : Represents e.v ρ) :
    Common M.geometry (M.kernelAt l N) d e := by
  obtain ⟨D,_,h⟩ := M.denominator_bound l N
  exact (vacuumEnds M l N).common (D := D) (fun v w => (h v w).2) rd re
    (M.vacuum_trace l N d) (M.vacuum_trace l N e)

theorem common_graph (rd : Represents d.v ρ) (re : Represents e.v ρ) (q : M.Shifting) :
    Common (M.polarLaw q.n q.fractions q.ν) (M.insertion l N q.F) d e := by
  obtain ⟨D,_,h⟩ := q.uniform l N
  exact (graphEnds l N q).common (D := D) (fun v w => (h v w).2) rd re
    (q.absolute l N d) (q.absolute l N e)

end UV.OpticalMoment.StateTrace
