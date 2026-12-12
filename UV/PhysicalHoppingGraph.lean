import UV.PhysicalHoppingIdentification

/-! Complete graph estimates for the two-band action. Labelled graph data
suffice: no hypotheses on manufactured slots, functions, end matches,
or integrands. The overall conserving delta is removed. -/

noncomputable section
open MeasureTheory Finset
namespace UV.SectorPlane.OrderedTwoBandPath
open HoppingPlacement

variable {V U E J : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    [Fintype E] [DecidableEq E] [Fintype J] {n : ℕ} {d : V → ℕ} {A : E → Fin n → ℝ}

theorem continuum_full_hopping (B : WilsonIncidenceBasis A) (b : Fin n → OSFourSpace)
    (owner : ((v : V) × Fin (d v)) ≃ (E × Bool) ⊕ U)
    (kind : E → OrderedPhotonKind) (ij : E → Fin 3 × Fin 3)
    (ext : U → ElectricMark) (C : ℂ) {a m g σ : ℝ} (ha : 0<a) (hg : 2*|g|<m) (hσ : 0<σ) :
    let mk := fun v i q => ownersAt owner kind ij ext (fun e => orderedPhotonChart (B.flow b q e)) v i
    let G := sewnLogGraph (D := Positions d) C (fun s _ => placedGraph B kind ij b mk s a m g σ)
    (∀ N f, Integrable (G N f)) ∧
      Summable (fun N : V → ℕ => ∑ f : Positions d N, ∫ y, ‖G N f y‖) := by
  classical
  intro mk G
  let p := fun q e => orderedPhotonChart (B.flow b q e)
  have hp e : Measurable (p · e) := orderedPhotonChart.measurable.comp (B.measurable_flow b e)
  letI : Fintype (ScalarProbes ext) := Fintype.ofFinite _
  exact sewnLogGraph_absolute volume C (D := Positions d)
    (fun s _ => placedGraph B kind ij b mk s a m g σ)
    (fun s => placedGraph_absolute B kind ij b mk (ownersAt_borel owner kind ij ext hp)
      (fun q => ownersEquiv owner kind ij ext (p q))
      (fun q => ownersEquiv_frequency owner kind ij ext (p q)) s ha hg hσ)

def boxTransfer (δ : Fin 3 → ℝ) (k : OrderedTorusTransfer) : ℝ × Spatial :=
  (k.2,orderedTorusMomentum δ k.1)

theorem torus_full_hopping (src dst : Fin n → Option (Fin n)) (u v : J → Option (Fin n))
    (b : Fin n → OrderedTorusTransfer)
    (owner : ((w : V) × Fin (d w)) ≃ ((Fin n ⊕ J) × Bool) ⊕ U)
    (kind : Fin n ⊕ J → OrderedPhotonKind) (ij : Fin n ⊕ J → Fin 3 × Fin 3)
    (ext : U → ElectricMark) (C : ℂ) {δ : Fin 3 → ℝ} {t a m g σ : ℝ} (ht : 0<t) (hδ : ∀ i, t ≤ δ i)
    (ha : 0<a) (hg : 2*|g|<m) (hσ : 0<σ) :
    let μ := Measure.pi (fun _ : J => orderedTorusTransferMeasure)
    let ν := Measure.pi (fun _ : V => hoppingFourierMeasure true)
    let T := orderedTorusTreeFlow src dst u v b
    let mk := fun w i q => ownersAt owner kind ij ext (fun e => boxTransfer δ (hoppingTorusRoute T q e)) w i
    let G := sewnLogGraph (D := HoppingFourierPlacements d) C
      (fun s _ => straightGraph kind ij T mk s δ a m g σ)
    (∀ N f, Integrable (G N f) (μ.prod ν)) ∧ Summable
      (fun N : V → ℕ => ∑ f : HoppingFourierPlacements d N, ∫ y, ‖G N f y‖ ∂μ.prod ν) := by
  classical
  intro μ ν T mk G
  let p := fun q e => boxTransfer δ (hoppingTorusRoute T q e)
  have hp e : Measurable (p · e) := by
    have hg' : Measurable (fun q => hoppingTorusRoute T q e) := by
      cases e with
      | inl i => exact measurable_ordered_torus_tree src dst u v b i
      | inr j => exact measurable_pi_apply j
    exact (measurable_snd.comp hg').prodMk
      ((measurable_of_countable (orderedTorusMomentum δ)).comp (measurable_fst.comp hg'))
  letI : Fintype (ScalarProbes ext) := Fintype.ofFinite _
  exact sewnLogGraph_absolute (μ.prod ν) C (D := HoppingFourierPlacements d)
    (fun s _ => straightGraph kind ij T mk s δ a m g σ)
    (fun s => straightGraph_absolute src dst u v b kind ij mk (ownersAt_borel owner kind ij ext hp)
      (fun q => ownersEquiv owner kind ij ext (p q))
      (fun q => ownersEquiv_frequency owner kind ij ext (p q)) s ht hδ ha hg hσ)

end UV.SectorPlane.OrderedTwoBandPath
