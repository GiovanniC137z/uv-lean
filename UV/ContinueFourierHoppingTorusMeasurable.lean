import UV.ContinueFourierHoppingMeasurable
import UV.ContinueFourierHoppingComponent

/-! Measurability for the mixed open and closed torus words with arbitrary
Borel routing of all transfers and unit polarizations. -/

noncomputable section
open MeasureTheory
namespace UV.SectorPlane

variable {Z : Type*} [MeasurableSpace Z]

def HoppingRoutedSlots.component {n : ℕ} (c : Bool)
    (D : HoppingRoutedSlots Z (n+if c then 2 else 1) (n+if c then 2 else 0))
    (p : Z → ℝ × Spatial) (z : Z) : HoppingFourierComponent c n := ⟨D.carrier z,D.spatial z,p z⟩

theorem HoppingRoutedSlots.measurable_componentWord {n : ℕ} (c : Bool)
    (D : HoppingRoutedSlots Z (n+if c then 2 else 1) (n+if c then 2 else 0)) (p : Z → ℝ × Spatial)
    (hD : D.borel) (hm : ∀ j, D.signedMass j ≠ 0) (hp : Measurable p) (δ : Fin 3 → ℝ) (g σ : ℝ) :
    Measurable (fun t : Z × hoppingFourierSpace c => (D.component c p t.1).word δ g σ t.2) := by
  cases c
  · exact measurable_const.mul (D.measurable_factors hD hm measurable_fst
      ((measurable_fst.comp hp).comp measurable_fst) ((measurable_snd.comp hp).comp measurable_fst) σ)
  · exact measurable_const.mul (D.measurable_factors hD hm measurable_fst
      (measurable_fst.comp measurable_snd)
      ((measurable_of_countable (orderedTorusMomentum δ)).comp (measurable_snd.comp measurable_snd)) σ)

end UV.SectorPlane
