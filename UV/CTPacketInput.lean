import UV.CommonSinkCharts

/-! One photon line and its two independently assigned denominators.
A true endpoint flag means that the vertex contains an open line.
A true budget flag assigns that end to a constrained edge. -/

noncomputable section
open MeasureTheory

namespace UV.SectorPlane

structure CTPacketInput {E : Type} (L : E → Bool → Bool → OSFourSpace → ℝ) : Prop where
  measurable : ∀ i s d, Measurable (L i s d)
  budget : ∀ δ : ℝ, 0<δ → ∃ W : OSFourSpace → ℝ, ∃ K : ℝ,
    Measurable W ∧ Integrable W ∧ (∀ q, 0 ≤ W q) ∧ 0 ≤ K ∧
    ∀ e s d q (i j : Bool),
      (i = true → s = false ∨ δ ≤ ‖(orderedPhotonChart q).2‖) →
      (j = true → d = false ∨ δ ≤ ‖(orderedPhotonChart q).2‖) →
      |L e s d q|^2 ≤ (if i then K else W q)*(if j then K else W q)

end UV.SectorPlane
