import UV.ThermalFinishGraph
import UV.ContinueFourierHoppingTorusMeasurable

/-! A switched graph retains the original mark counts and the shifts
induced by the switch transfers. The number of independent switch
frequencies may vary with the hopping counts. -/
noncomputable section

open MeasureTheory Real Set
namespace UV.SectorPlane.Instantaneous

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

private theorem charged_measurable {N : ℕ} (D : HoppingRoutedSlots Z (N+2) (N+2))
    (hD : D.borel) (hm : ∀ j, D.signedMass j ≠ 0) {q : Y → Z} (hq : Measurable q)
    {x : Y → hoppingFourierSpace true} (hx : Measurable x) {σ : Y → ℝ} (hσ : Measurable σ)
    (δ : Fin 3 → ℝ) (g : ℝ) :
    Measurable (fun y => (D.component (n:=N) true (fun _ => 0) (q y)).word δ g (σ y) (x y)) := by
  let k := fun y => orderedTorusMomentum δ (x y).2
  have hk : Measurable k := (measurable_of_countable (orderedTorusMomentum δ)).comp hx.snd
  apply measurable_const.mul
  apply Measurable.mul
  · exact Finset.measurable_prod _ fun j _ => measurable_carrier_slot (hm j) ((hD.1 j).comp hq) hx.fst
      (fun l z => D.carrierMarks j l (q z)) (fun l => (hD.2.1 j l).comp hq)
  · apply Complex.continuous_ofReal.measurable.comp
    apply Finset.measurable_prod
    intro j _
    change Measurable (fun y => (D.spatial (q y) j).value (σ y) (k y))
    simp_rw [scaled_value (D.spatial _ j)]
    apply (hσ.pow_const (D.spatialCount j)).mul
    exact measurable_spatial_slot_directions 1 (fun l z => D.directions j l (q z))
      (fun l => (hD.2.2.2.2 j l).comp hq) (hσ.smul ((hD.2.2.1 j).comp hq)) (hσ.smul hk)
      (fun l z => σ z • D.spatialMarks j l (q z)) (fun l => hσ.smul ((hD.2.2.2.1 j l).comp hq))

private theorem projected_measurable (δ : Fin 3 → ℝ) (kind : OrderedPhotonKind) (i j : Fin 3)
    {a : Y → ℝ} {w : Y → OrderedTorusTransfer} (ha : Measurable a) (hw : Measurable w) :
    Measurable (fun y => kind.torusProjected δ (a y) i j (w y)) := by
  have hK : Measurable (fun y => ‖orderedTorusMomentum δ (w y).1‖) :=
    (measurable_of_countable (fun k => ‖orderedTorusMomentum δ k‖)).comp hw.fst
  have hz := measurableSet_eq_fun hw.fst (measurable_const (a:=0))
  unfold OrderedPhotonKind.torusProjected
  apply Measurable.mul
  · unfold OrderedPhotonKind.torusBare
    apply Measurable.div
    · cases kind <;> simp only [OrderedPhotonKind.torusLine,orderedTorusCoulomb,orderedTorusTransverse] <;>
        apply Measurable.ite hz measurable_const <;> fun_prop
    · cases kind <;> simp only [torusCarrierWeight] <;> fun_prop
  · cases kind
    · exact (measurable_of_countable (fun k => orderedSpatialProjector i j (orderedTorusMomentum δ k))).comp hw.fst
    · exact measurable_const

abbrev Switches (k : ℕ) := Fin k → ℝ
abbrev Modes (J V : Type*) := PhotonSpace J × ChargedSpace V

variable {J V X : Type*} {n : ℕ} {N : V → ℕ} {M k : ℕ} {m : ℝ}
    {kind : Fin n ⊕ J → OrderedPhotonKind}

/-- Each signed scalar endpoint is bijected with its actual temporal
slot. Extra exterior scalar marks belong to X. All shifts are Borel. -/
structure Routed (kind : Fin n ⊕ J → OrderedPhotonKind) (X : Type*) (m : ℝ) (M : ℕ)
    (N : V → ℕ) (k : ℕ) where
  ij : Fin n ⊕ J → Fin 3 × Fin 3
  tree : Switches k → PhotonSpace J → Fin n → OrderedTorusTransfer
  tree_meas : ∀ i, Measurable (fun p : Switches k × PhotonSpace J => tree p.1 p.2 i)
  slots : (v : V) → HoppingRoutedSlots (Switches k × PhotonSpace J) (N v+2) (N v+2)
  borel : ∀ v, (slots v).borel
  valid : ∀ v z, ((slots v).closedWord z).valid m M
  matchEnds : ∀ s q, HoppingComponentMark
    (fun v => (slots v).component (n:=N v) true (fun _ => 0) (s,q)) ≃ HoppingScalarEnd kind ⊕ X
  signed : ∀ s q (i : HoppingScalarEnd kind), hoppingComponentFrequency
    (fun v => (slots v).component (n:=N v) true (fun _ => 0) (s,q)) ((matchEnds s q).symm (.inl i)) =
      if i.2 then (hoppingTorusRoute (tree s) q i.1).2 else -(hoppingTorusRoute (tree s) q i.1).2
  eliminated : Switches k × Modes J V → ℝ
  solved : Measurable eliminated

namespace Routed

variable (D : Routed kind X m M N k)

def L (s : Switches k) (v : V) (q : PhotonSpace J) : HoppingFourierComponent true (N v) :=
  (D.slots v).component true (fun _ => 0) (s,q)

theorem mass (hm : 0<m) (v : V) (j) : (D.slots v).signedMass j ≠ 0 := by
  have ha : |(D.slots v).signedMass j| = m := (D.valid v (0,0)).1 j
  exact abs_pos.mp (ha.symm ▸ hm)

variable [Fintype J] [Fintype V]

def graph (δ : Fin 3 → ℝ) (κ g : ℝ) (r : Depth) (s : Switches k) :=
  hoppingTorusGraph kind D.ij (D.tree s) δ r g (sqrt (κ*(r:ℝ))) (D.L s)

theorem measurable (hm : 0 < m) (δ : Fin 3 → ℝ) (κ g : ℝ) {r : Y → Depth}
    {s : Y → Switches k} {z : Y → Modes J V} (hr : Measurable r) (hs : Measurable s)
    (hz : Measurable z) : Measurable (fun y => D.graph δ κ g (r y) (s y) (z y)) := by
  have hp (e) : Measurable (fun y => hoppingTorusRoute (D.tree (s y)) (z y).1 e) := by
    cases e with
    | inl i => exact (D.tree_meas i).comp (hs.prodMk hz.fst)
    | inr j => exact (measurable_pi_apply j).comp hz.fst
  apply Measurable.mul
  · exact Complex.continuous_ofReal.measurable.comp (Finset.measurable_prod _ fun e _ =>
      projected_measurable δ (kind e) (D.ij e).1 (D.ij e).2 (measurable_subtype_coe.comp hr) (hp e))
  · exact Finset.measurable_prod _ fun v _ =>
      charged_measurable (D.slots v) (D.borel v) (D.mass hm v) (hs.prodMk hz.fst)
        ((measurable_pi_apply v).comp hz.snd) ((measurable_const.mul (measurable_subtype_coe.comp hr)).sqrt) δ g

end Routed

/-- The estimate includes the charged four-momenta and every chord. Its
constant is independent of the number and size of all switch transfers. -/
theorem routed_cost (V X : Type*) [Fintype V] [Fintype X] [Fintype J]
    (kind : Fin n ⊕ J → OrderedPhotonKind) {δ : Fin 3 → ℝ} {d κ m : ℝ}
    (hd : 0<d) (hδ : ∀ i, d ≤ δ i) (hκ : 0<κ) (hm : 0<m) (g : ℝ) (M : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r : Depth) {N : V → ℕ} {k : ℕ} (D : Routed kind X m M N k) (s : Switches k),
      let G := D.graph δ κ g r s
      Integrable G (graphMeasure J V) ∧
        (∫ z, ‖G z‖ ∂graphMeasure J V) ≤ B*(1+(r:ℝ)⁻¹)^(2*Fintype.card V+2*Fintype.card J) *
          ∏ v, (|g|/m)^(N v) := by
  obtain ⟨B,hB,h⟩ := graph_cost V X kind hd hδ hκ hm g M
  refine ⟨B,hB,?_⟩
  intro r N k D s
  apply h r N D.ij (D.tree s) (fun i => (D.tree_meas i).comp (measurable_const.prodMk measurable_id))
    (D.L s) (fun v q => D.valid v (s,q)) _ (D.matchEnds s) (D.signed s)
  intro v
  exact charged_measurable (D.slots v) (D.borel v) (D.mass hm v)
    (measurable_const.prodMk measurable_fst) measurable_snd measurable_const δ g

end UV.SectorPlane.Instantaneous
