import UV.WilsonFiniteSourceCriteria
import UV.ChargedPreparationMagnetic

/-! The charged Friedrichs preparations on the minimizing radial chart.
The duration marginal controls the original Wilson sources, and the
midpoint measure enters the distinct marked magnetic return. -/

noncomputable section
namespace UV.ChargedBridge

open MeasureTheory Set UV.WilsonCharge UV.CollarEigenmode UV.RevisionBoundary
open scoped ENNReal ContDiff

/-- All clauses for one and the same normalized preparation. -/
def FibreTests (mid : Measure ℝ) : Prop :=
  let μ := normalizedDuration mid
  IsProbabilityMeasure μ ∧ μ {0} = 0 ∧
    (∀ p : ℝ, 0 < p → (∫⁻ L in Ioi (0 : ℝ), ENNReal.ofReal (L^(-p)) ∂μ) < ⊤) ∧
    (∀ (n : ℕ) (m w : ℝ) (u : ℝ → ℂ), ContDiff ℝ ∞ u → Function.support u ⊆ Icc (1 : ℝ) 2 →
      AveragedSourceOrder u m w n μ) ∧
    ∀ (m : ℝ) {T : ℝ}, 0 < T → zeroVisitCost m T 0 + massWeightedNormalReturn m T mid ≠ ⊤

private theorem fibre_of_cost (mid : Measure ℝ) (prob : IsProbabilityMeasure (normalizedDuration mid))
    (atom : (normalizedDuration mid) {0} = 0)
    (inverse : ∀ p : ℝ,0 < p → (∫⁻ L in Ioi (0 : ℝ), ENNReal.ofReal (L^(-p)) ∂normalizedDuration mid) < ⊤)
    (cost : ∀ n : ℕ,(∫⁻ L in Ici (0 : ℝ), (wilsonVisitBudget L)^n ∂normalizedDuration mid) < ⊤)
    (marked : ∀ (m : ℝ) {T : ℝ},0 < T → zeroVisitCost m T 0 + massWeightedNormalReturn m T mid ≠ ⊤) :
    FibreTests mid :=
  ⟨prob, atom, inverse, fun n m w _ hu hs => averaged_source_of_cost hu hs m w n _ (cost n), marked⟩

theorem ground_fibre_graphs (J : AngularCharge) :
    ∃ E u g, NormalizedDirichletMode (J : ℤ) E u g ∧
      (∀ E' v h, NormalizedDirichletMode (J : ℤ) E' v h → E ≤ E') ∧ FibreTests (midpointLaw u) := by
  obtain ⟨E,u,g,mode,lowest,prob,atom,inverse,cost⟩ := lowest_charged_return J
  exact ⟨E,u,g,mode,lowest,fibre_of_cost _ prob atom inverse cost
    (fun m _ hT => ChargedPreparationMagnetic.ground_marked_return mode m hT)⟩

theorem sector_heat_fibre_graphs (J : AngularCharge) (b : ChargedBasis J) {β : ℝ} (hβ : 0 < β) :
    FibreTests (normalizeLaw (heatMidpoints β b.energy b.u)) := by
  obtain ⟨_,_,_,prob,atom,inverse,cost⟩ := single_heat_preparation J b hβ
  exact fibre_of_cost _ prob atom inverse cost (fun m _ hT => ChargedPreparationMagnetic.heat_sector_marked_return J b hβ m hT)

theorem all_heat_fibre_graphs (b : (J : AngularCharge) → ChargedBasis J) {β : ℝ} (hβ : 0 < β) :
    FibreTests (normalizeLaw (heatMidpoints β
      (fun s : (Σ J : AngularCharge, (b J).index) => (b s.1).energy s.2)
      (fun s => (b s.1).u s.2))) := by
  obtain ⟨_,_,_,prob,atom,inverse,cost⟩ := all_charges_heat_preparation b hβ
  exact fibre_of_cost _ prob atom inverse cost (fun m _ hT => ChargedPreparationMagnetic.all_charges_heat_marked_return b hβ m hT)

/-- The spectral bases are supplied by the charged Green problem. A
single choice works for every positive temperature parameter. -/
theorem charged_fibre_source_preparations :
    ∃ b : (J : AngularCharge) → ChargedBasis J,
      (∀ J β, 0 < β → FibreTests (normalizeLaw (heatMidpoints β (b J).energy (b J).u))) ∧
      ∀ β, 0 < β → FibreTests (normalizeLaw (heatMidpoints β
        (fun s : (Σ J : AngularCharge, (b J).index) => (b s.1).energy s.2)
        (fun s => (b s.1).u s.2))) := by
  let b := fun J => Classical.choice (charged_basis_exists J)
  exact ⟨b, fun J _ hβ => sector_heat_fibre_graphs J (b J) hβ, fun _ hβ => all_heat_fibre_graphs b hβ⟩

end UV.ChargedBridge
