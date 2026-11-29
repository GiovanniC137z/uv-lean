import UV.ContinueFourierHoppingOpen
import UV.ContinueFourierHoppingTorusLoop

/-! Mixed charged configurations. Only closed components contribute
independent charged four-momentum variables. Open components use their
specified entering momenta. -/

noncomputable section

open MeasureTheory

namespace UV.SectorPlane

abbrev hoppingFourierSpace : Bool → Type
  | true => ℝ × OrderedHopWinding
  | false => Unit

instance hoppingFourierMeasurable (c : Bool) : MeasurableSpace (hoppingFourierSpace c) :=
  match c with
  | true => inferInstanceAs (MeasurableSpace (ℝ × OrderedHopWinding))
  | false => inferInstanceAs (MeasurableSpace Unit)

def hoppingFourierMeasure (c : Bool) : Measure (hoppingFourierSpace c) :=
  match c with
  | true => (volume : Measure ℝ).prod (Measure.count : Measure OrderedHopWinding)
  | false => Measure.dirac ()

instance (c : Bool) : SigmaFinite (hoppingFourierMeasure c) := by
  cases c <;> unfold hoppingFourierMeasure <;> infer_instance

structure HoppingFourierComponent (c : Bool) (n : ℕ) where
  time : Fin (n+if c then 2 else 1) → HoppingCarrierSlot
  space : Fin (n+if c then 2 else 0) → HoppingSpatialSlot
  entering : ℝ × Spatial

def HoppingFourierComponent.valid {c n} (L : HoppingFourierComponent c n) (m : ℝ) (M : ℕ) : Prop :=
  (∀ j, |(L.time j).signedMass|=m) ∧ (∑ j, (L.time j).degree) ≤ M ∧ (∑ j, (L.space j).degree) ≤ M

def HoppingFourierComponent.word {c n} (L : HoppingFourierComponent c n) (δ : Fin 3 → ℝ)
    (g σ : ℝ) : hoppingFourierSpace c → ℂ :=
  match c,L with
  | true,L => fun x => (HoppingFourierLoop.mk L.time L.space).word g σ (x.1,orderedTorusMomentum δ x.2)
  | false,L => fun _ => (HoppingFourierOpen.mk L.time L.space L.entering).word g σ

def hoppingComponentBudget (c : Bool) (m g : ℝ) {δ : Fin 3 → ℝ} (hδ : ∀ i, 0 < δ i)
    {σ : ℝ} (hσ : 0<σ) (M : ℕ) := if c then hoppingTorusBudget m g hδ hσ M else hoppingOpenBudget m hσ M

theorem hopping_component_budget_nonneg (c : Bool) {m : ℝ} (hm : 0<m) (g : ℝ) {δ : Fin 3 → ℝ}
    (hδ : ∀ i, 0 < δ i) {σ : ℝ} (hσ : 0<σ) (M : ℕ) : 0 ≤ hoppingComponentBudget c m g hδ hσ M := by
  cases c
  · exact hopping_open_budget_nonneg hm hσ M
  · exact hopping_torus_budget_nonneg hm g hδ hσ M

theorem HoppingFourierComponent.absolute_cost {c n} (L : HoppingFourierComponent c n) {m σ : ℝ}
    (hm : 0<m) (hσ : 0<σ) {δ : Fin 3 → ℝ} (hδ : ∀ i, 0 < δ i) (g : ℝ) {M : ℕ} (hL : L.valid m M) :
    Integrable (L.word δ g σ) (hoppingFourierMeasure c) ∧
      (∫ x, ‖L.word δ g σ x‖ ∂hoppingFourierMeasure c) ≤
        (hoppingComponentBudget c m g hδ hσ M*(|g|/m)^n)*∏ j, (L.time j).weight := by
  cases c
  · let U : HoppingFourierOpen n := ⟨L.time,L.space,L.entering⟩
    change Integrable (fun _ : Unit => U.word g σ) (Measure.dirac ()) ∧
      (∫ _ : Unit, ‖U.word g σ‖ ∂Measure.dirac ()) ≤ _
    exact ⟨integrable_const _,by simpa using U.absolute_cost hm hσ g hL⟩
  · exact (HoppingFourierLoop.mk L.time L.space).torus_cost hm hσ hδ g hL

end UV.SectorPlane
