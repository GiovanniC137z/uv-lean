import UV.OpticalStateTraceSign
import UV.OpticalStateTraceMask

/-! After summing the preparation index, the entire remaining signed graph density is Lipschitz in the nuclear cost of a state difference. There is no loss in the graph constant. -/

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

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F : State → State → Z → ℂ} {ρ σ : State →L[ℂ] State}
  {d e : Preparation} {D C : ℝ}
open ContinuousLinearMap
namespace Ends
variable (A : Ends μ F)

include A in
theorem stability [SFinite μ] (hD : 0 ≤ D)
    (h : ∀ v w, (∫ z, ‖F v w z‖ ∂μ) ≤ ‖v‖ * (D*‖w‖))
    (hp : ρ.IsPositive) (hq : σ.IsPositive) (rd : Represents d.v ρ) (re : Represents e.v σ)
    (hd : Integrable (d.folded F) (Measure.count.prod μ))
    (he : Integrable (e.folded F) (Measure.count.prod μ))
    {J : Type} (c : NuclearCost J (ρ - σ) C) :
    (∫ z, ‖Ends.kernel d F z - Ends.kernel e F z‖ ∂μ) ≤ D*C := by
  have a : Integrable (Ends.kernel d F) μ := hd.integral_prod_right
  have b : Integrable (Ends.kernel e F) μ := he.integral_prod_right
  obtain ⟨g,m,p,u⟩ := phase_read (a.sub b)
  simp only [Pi.sub_apply] at u
  rw [←u]
  exact A.masked_variation m p hD h hp hq rd re hd he c

end Ends

variable (M : Model) (l : ℤ) (N : ℕ)

theorem graph_stability (q : M.Shifting) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ρ σ : State →L[ℂ] State} {d e : Preparation}
      {J : Type} {C : ℝ}, ρ.IsPositive → σ.IsPositive →
      Represents d.v ρ → Represents e.v σ → NuclearCost J (ρ - σ) C →
      let F := M.insertion l N q.F
      (∫ z, ‖Ends.kernel d F z - Ends.kernel e F z‖ ∂M.polarLaw q.n q.fractions q.ν) ≤ K*C ∧
      ‖(q.term l N d).value - (q.term l N e).value‖ ≤ K*C := by
  obtain ⟨K,k,h⟩ := q.uniform l N
  refine ⟨K,k,?_⟩
  intro ρ σ d e J C hp hq rd re c F
  have A := graphEnds l N q
  have u := q.absolute l N d
  have v := q.absolute l N e
  exact ⟨A.stability k (fun x y => (h x y).2) hp hq rd re u v c,
    A.variation k (fun x y => (h x y).2) hp hq rd re u v c⟩

theorem vacuum_stability :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ρ σ : State →L[ℂ] State} {d e : Preparation}
      {J : Type} {C : ℝ}, ρ.IsPositive → σ.IsPositive →
      Represents d.v ρ → Represents e.v σ → NuclearCost J (ρ - σ) C →
      ‖(M.angularVacuum l N d).value - (M.angularVacuum l N e).value‖ ≤ K*C := by
  obtain ⟨K,k,h⟩ := M.denominator_bound l N
  refine ⟨K,k,?_⟩
  intro ρ σ d e J C hp hq rd re c
  exact (vacuumEnds M l N).variation k (fun x y => (h x y).2) hp hq rd re
    (M.vacuum_trace l N d) (M.vacuum_trace l N e) c

end UV.OpticalMoment.StateTrace
