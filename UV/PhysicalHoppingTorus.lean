import UV.PhysicalHoppingOrdinary
import UV.ContinueFourierHoppingTorusSum

/-! All electric marks on a torus are placed on the lifted intervals or
straight hops, with their phases retained. At the actual tree transfers
the signed scalar frequencies yield the two weights of each Coulomb edge. -/
noncomputable section
open MeasureTheory Finset
namespace UV.SectorPlane.OrderedTwoBandPath
open HoppingPlacement

variable {V J X : Type*} [Fintype V] [DecidableEq V] [Fintype J] [Fintype X]
    {d N : V → ℕ} {n : ℕ}

omit [DecidableEq V] [Fintype V] in
private theorem straightBand_word (f : HoppingFourierPlacements d N) (w : V) (s : Bool)
    (m : ℝ) (mk : Fin (d w) → ElectricMark) (δ : Fin 3 → ℝ) (g σ : ℝ)
    (p : ℝ × OrderedHopWinding) :
    (straightBand f w s m mk).word δ g σ p =
    ((straightPlacement (f w) mk).chargedLoop (bandMass (N w) s m)).word g σ (p.1,orderedTorusMomentum δ p.2) :=
  rfl

def straightGraph (kind : Fin n ⊕ J → OrderedPhotonKind) (ij : Fin n ⊕ J → Fin 3 × Fin 3)
    (T : (J → OrderedTorusTransfer) → Fin n → OrderedTorusTransfer)
    (mk : (v : V) → Fin (d v) → (J → OrderedTorusTransfer) → ElectricMark)
    (s : V → Bool) (δ : Fin 3 → ℝ) (a m g σ : ℝ) (f : HoppingFourierPlacements d N)
    (z : (J → OrderedTorusTransfer) × (V → hoppingFourierSpace true)) : ℂ :=
  (∏ w, (straightPlacement (f w) (mk w · z.1)).coefficient) *
    hoppingTorusGraph kind ij T δ a g σ (fun w q => straightBand f w (s w) m (mk w · q)) z

/-- Every ordinary placement is taken with its actual coefficient. No
exclusion of a small nonzero spatial lattice momentum is made. -/
theorem straightGraph_absolute
    (src dst : Fin n → Option (Fin n)) (u v : J → Option (Fin n)) (b : Fin n → OrderedTorusTransfer)
    (kind : Fin n ⊕ J → OrderedPhotonKind) (ij : Fin n ⊕ J → Fin 3 × Fin 3)
    (mk : (w : V) → Fin (d w) → (J → OrderedTorusTransfer) → ElectricMark)
    (hmk : ∀ w i, ElectricMark.borel (mk w i))
    (ends : ∀ q, ScalarLabels (fun w => (mk w · q)) ≃ HoppingScalarEnd kind ⊕ X)
    (he : ∀ q (e : HoppingScalarEnd kind), let i := (ends q).symm (.inl e)
      let p := hoppingTorusRoute (orderedTorusTreeFlow src dst u v b) q e.1
      (mk i.1 i.2 q).frequency = if e.2 then p.2 else -p.2)
    (s : V → Bool) {δ : Fin 3 → ℝ} {t a m g σ : ℝ} (ht : 0<t) (hδ : ∀ i, t ≤ δ i)
    (ha : 0<a) (hg : 2*|g|<m) (hσ : 0<σ) :
    let μ := Measure.pi (fun _ : J => orderedTorusTransferMeasure)
    let ν := Measure.pi (fun _ : V => hoppingFourierMeasure true)
    let G := fun (N : V → ℕ) (f : HoppingFourierPlacements d N) =>
      straightGraph kind ij (orderedTorusTreeFlow src dst u v b) mk s δ a m g σ f
    (∀ N f, Integrable (G N f) (μ.prod ν)) ∧
      Summable (fun N : V → ℕ => ∑ f : HoppingFourierPlacements d N, ∫ y, ‖G N f y‖ ∂μ.prod ν) := by
  intro μ ν G
  let P := J → OrderedTorusTransfer
  let L := fun (N : V → ℕ) (f : HoppingFourierPlacements d N) (w : V) (q : P) =>
    straightBand f w (s w) m (mk w · q)
  let M := ∑ w, d w
  have hM w : d w ≤ M := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ w)
  have hm : 0<m := by linarith [abs_nonneg g]
  have hL N f w q : (L N f w q).valid m M :=
    chargedLoop_valid (straightPlacement (f w) (mk w · q))
      (sign := bandMass (N w) (s w) m) (fun _ => orderedHop_abs_signed_mass hm _)
      ((straightPlacement_cost _ _).1.le.trans (hM w))
  have hMeas N f w :
      Measurable (fun z : P × hoppingFourierSpace true => (L N f w z.1).word δ g σ z.2) := by
    have hs j : bandMass (N w) (s w) m j ≠ 0 := abs_pos.mp
      ((orderedHop_abs_signed_mass hm (orderedHopBand (s w) j)).symm ▸ hm)
    have h := measurable_charged _ (straightPlacement_borel (f w) (mk w) (hmk w)) hs hσ g
    have hπ : Measurable (fun z : P × ℝ × OrderedHopWinding => (z.1,z.2.1,orderedTorusMomentum δ z.2.2)) :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_of_countable (orderedTorusMomentum δ)).comp (measurable_snd.comp measurable_snd)))
    simp only [L, straightBand_word]
    have hq := h.comp hπ
    simp only [Function.comp_def] at hq
    exact hq
  have hR (N : V → ℕ) (f : HoppingFourierPlacements d N) (q : P) :=
    straightBand_labels f s m (fun w => (mk w · q))
  choose R hR' using hR
  have hE (N : V → ℕ) (f : HoppingFourierPlacements d N) (q : P) (e : HoppingScalarEnd kind) :
      hoppingComponentFrequency (L N f · q) (((R N f q).trans (ends q)).symm (.inl e)) =
      if e.2 then (hoppingTorusRoute (orderedTorusTreeFlow src dst u v b) q e.1).2
      else -(hoppingTorusRoute (orderedTorusTreeFlow src dst u v b) q e.1).2 := by
    let i := (ends q).symm (.inl e)
    have h := hR' N f q ((R N f q).symm i)
    rw [Equiv.apply_symm_apply] at h
    exact h.trans (he q e)
  have h := hopping_torus_graph_summable src dst u v b kind ij ht hδ ha hg hσ M d L hL hMeas
    (fun N f q => (R N f q).trans (ends q)) hE
  let H := fun N f => hoppingTorusGraph kind ij (orderedTorusTreeFlow src dst u v b) δ a g σ (L N f)
  have heq N f y : ‖G N f y‖ = ‖H N f y‖ := by
    simp only [G,straightGraph,norm_mul,norm_prod,(straightPlacement_cost _ _).2,prod_const_one,one_mul]
    rfl
  refine ⟨fun N f => ?_,by simp_rw [heq]; exact h.2⟩
  have hc : Measurable (fun z : P × (V → hoppingFourierSpace true) =>
      ∏ w, (straightPlacement (f w) (mk w · z.1)).coefficient) :=
    measurable_prod _ (fun w _ => (straightPlacement_borel (f w) (mk w) (hmk w)).1.comp measurable_fst)
  exact (h.1 N f).norm.mono' (hc.aestronglyMeasurable.mul (h.1 N f).aestronglyMeasurable)
    (ae_of_all _ fun y => (heq N f y).le)

end UV.SectorPlane.OrderedTwoBandPath
