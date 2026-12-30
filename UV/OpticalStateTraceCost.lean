import UV.OpticalStateTraceRebuild
import UV.OpticalStateTraceResult

/-! For a nonzero positive operator, finite nuclear cost and existence of square-summable preparation columns are equivalent with the same bound. Every such family attains the least cost. -/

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

variable {ρ : State →L[ℂ] State} (hp : ρ.IsPositive) (hn : ρ ≠ 0)

def costs (ρ : State →L[ℂ] State) :=
  {C : ℝ | ∃ J : Type, NuclearCost J ρ C}

include hp hn
theorem preparation_iff (C : ℝ) : C ∈ costs ρ ↔
    ∃ d : Preparation, Represents d.v ρ ∧ (∑' n, ‖d.v n‖^2) ≤ C := by
  constructor
  · rintro ⟨J,h⟩
    exact preparation h hp hn
  · rintro ⟨d,r,u⟩
    exact ⟨ℕ,(column_cost hp d.trace r).mono u⟩

theorem least_cost (d : Preparation) (r : Represents d.v ρ) :
    IsLeast (costs ρ) (∑' n, ‖d.v n‖^2) := by
  refine ⟨⟨ℕ,column_cost hp d.trace r⟩,?_⟩
  intro C h
  obtain ⟨e,re,he⟩ := (preparation_iff hp hn C).mp h
  exact (weight_eq r re).trans_le he

theorem budget_iff {d : Preparation} (r : Represents d.v ρ) (C : ℝ) :
    C ∈ costs ρ ↔ (∑' n, ‖d.v n‖^2) ≤ C :=
  ⟨fun h => (least_cost hp hn d r).2 h,
    fun h => (preparation_iff hp hn C).mpr ⟨d,r,h⟩⟩

end UV.OpticalMoment.StateTrace
