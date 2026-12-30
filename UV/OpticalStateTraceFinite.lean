import UV.OpticalStateTraceTail

/-! Finite preparations built from any decomposition recover the same fixed-order optical coefficients as the original state. No photon or charged momentum is truncated. -/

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

theorem finite_graph_error (q : M.Shifting) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : Preparation) (s : Finset ℕ),
      let e := partialState d s
      let F := M.insertion l N q.F
      (∫ z, ‖Ends.kernel d F z - Ends.kernel e F z‖ ∂M.polarLaw q.n q.fractions q.ν)
          ≤ K * lost d s ∧
      ‖(q.term l N d).value - (q.term l N e).value‖ ≤ K * lost d s := by
  obtain ⟨K,k,h⟩ := graph_stability M l N q
  exact ⟨K,k,fun d s => h (state_positive d) (state_positive (partialState d s))
    (state_represents d) (state_represents (partialState d s)) (lost_cost d s)⟩

theorem finite_connected {ρ : State →L[ℂ] State} {d e : Preparation}
    (rd : Represents d.v ρ) (re : Represents e.v ρ) (A D : M.GraphOrders) (n : ℕ) :
    Tendsto (fun s => sum (normalized M l N A D (partialState d s) n)) atTop
      (𝓝 (sum (normalized M l N A D e n))) ∧
    Tendsto (fun s => sum (logarithm (M.vacuumGraphs l N (partialState d s) D) n)) atTop
      (𝓝 (sum (logarithm (M.vacuumGraphs l N e D) n))) := by
  obtain ⟨u,v⟩ := connected_eq M l N rd re A D n
  rw [←u,←v]
  exact connected_limit (finite_approximation d) M l N A D n

end UV.OpticalMoment.StateTrace
