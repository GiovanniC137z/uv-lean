import UV.PhysicalOpenComponent

/-! Arbitrary charged endpoint pairs, closed components and external photon
probes with one photon variable on every chord. The bound is uniform in the
entering momenta, external transfers and all open band labels. -/
noncomputable section
open MeasureTheory Finset
namespace UV.SectorPlane.OrderedTwoBandPath

variable {V U J : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Fintype J]
    {n : ℕ} {d N : V → ℕ}

def pathMajorant (d : V → ℕ) (r W : ℝ) (D : V → ℝ) (N : V → ℕ) : ℝ :=
  (Fintype.card (HoppingFourierPlacements d N):ℝ) * (|W| * ∏ w, D w * r^(N w))

theorem pathMajorant_summable (d : V → ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r<1)
    (W : ℝ) (D : V → ℝ) (hD : ∀ w, 0 ≤ D w) : Summable (pathMajorant d r W D) := by
  have h := hopping_fourier_allocations_summable d hr hr' D hD |W|
    (fun N _ => |W| * ∏ w, D w * r^(N w))
    (fun N _ => mul_nonneg (abs_nonneg _)
      (prod_nonneg fun w _ => mul_nonneg (hD w) (pow_nonneg hr _))) (fun _ _ => le_rfl)
  simpa only [sum_const,card_univ,nsmul_eq_mul,pathMajorant] using h

theorem pathMajorant_bound (c : V → Bool) {r : ℝ} (hr : 0 ≤ r)
    (W : ℝ) (D : V → ℝ) (hD : ∀ w, 0 ≤ D w) (term : PathPositions c d N → ℝ)
    (hb : ∀ f, term f ≤ W * ∏ w, D w * r^(N w)) :
    (∑ f, term f) ≤ pathMajorant d r W D N := by
  have hc : Fintype.card (PathPositions c d N) ≤ Fintype.card (HoppingFourierPlacements d N) := by
    simp only [PathPositions,EndAssignment,HoppingFourierPlacements,Fintype.card_pi,prod_const,Fintype.card_fin]
    apply prod_le_prod'
    intro w _
    exact Nat.pow_le_pow_left (by split <;> omega) _
  apply (sum_le_sum fun f _ => hb f).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self W)
    (prod_nonneg fun w _ => mul_nonneg (hD w) (pow_nonneg hr _))) (by positivity) |>.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (mul_nonneg (abs_nonneg _)
        (prod_nonneg fun w _ => mul_nonneg (hD w) (pow_nonneg hr _))))

def pathGraph (c : V → Bool) (src dst : Fin n → Option (Fin n)) (u v : J → Option (Fin n))
    (b : Fin n → OrderedTorusTransfer)
    (owner : ((w : V) × Fin (d w)) ≃ ((Fin n ⊕ J) × Bool) ⊕ U)
    (kind : Fin n ⊕ J → OrderedPhotonKind) (ij : Fin n ⊕ J → Fin 3 × Fin 3)
    (ext : U → ElectricMark) (s t : V → Bool) (p : V → ℝ × Spatial) (δ : Fin 3 → ℝ)
    (a m g σ : ℝ) (f : PathPositions c d N) :=
  let T := orderedTorusTreeFlow src dst u v b
  let mk := fun q => ownersAt owner kind ij ext (fun e => boxTransfer δ (hoppingTorusRoute T q e))
  wilsonJointFactors (fun q => hoppingTorusPhotonWord kind ij δ a (hoppingTorusRoute T q))
    (fun w q => pathSymbol (c w) (N w) (f w) (mk q w) (s w) (t w) m g σ (p w) δ)

/-- The same summable bound works for all exterior data. The tree transfer
can be fixed, including a bridge. Closed components alone carry independent
charged momenta. Open components have a one-point measure and prescribed
entering momentum, and can have zero hops. -/
theorem mixed_torus_hopping (c : V → Bool) (src dst : Fin n → Option (Fin n)) (u v : J → Option (Fin n))
    (owner : ((w : V) × Fin (d w)) ≃ ((Fin n ⊕ J) × Bool) ⊕ U)
    (kind : Fin n ⊕ J → OrderedPhotonKind) (ij : Fin n ⊕ J → Fin 3 × Fin 3)
    {δ : Fin 3 → ℝ} {h a m g σ : ℝ} (hh : 0<h) (hδ : ∀ i, h ≤ δ i)
    (ha : 0<a) (hg : 2*|g|<m) (hσ : 0<σ) :
    let μ := Measure.pi (fun _ : J => orderedTorusTransferMeasure)
    let ν := Measure.pi (fun w => hoppingFourierMeasure (c w))
    ∃ K : (V → ℕ) → ℝ, Summable K ∧ ∀ (b : Fin n → OrderedTorusTransfer)
      (ext : U → ElectricMark) (s t : V → Bool) (p : V → ℝ × Spatial),
      let G := fun (N : V → ℕ) (f : PathPositions c d N) =>
        pathGraph c src dst u v b owner kind ij ext s t p δ a m g σ f
      (∀ N f, Integrable (G N f) (μ.prod ν)) ∧
      (∀ N, (∑ f : PathPositions c d N, ∫ y, ‖G N f y‖ ∂μ.prod ν) ≤ K N) ∧
      Summable (fun N : V → ℕ => ∑ f : PathPositions c d N, ∫ y, ‖G N f y‖ ∂μ.prod ν) := by
  classical
  intro μ ν
  let M := ∑ w, d w
  have hM w : d w ≤ M := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ w)
  have hm : 0<m := by linarith [abs_nonneg g]
  let W := hoppingTorusPhotonBudget kind δ h a
  let D := fun w => hoppingComponentBudget (c w) m g (fun i => hh.trans_le (hδ i)) hσ M
  have hD w : 0 ≤ D w := hopping_component_budget_nonneg _ hm _ _ hσ _
  have hr := div_nonneg (abs_nonneg g) hm.le
  have hs := pathMajorant_summable d hr ((div_lt_one hm).mpr (by linarith [abs_nonneg g])) W D hD
  refine ⟨_,hs,?_⟩
  intro b ext s t p G
  let T := orderedTorusTreeFlow src dst u v b
  let k := fun q e => boxTransfer δ (hoppingTorusRoute T q e)
  have hk e : Measurable (k · e) := by
    have hg' : Measurable (fun q => hoppingTorusRoute T q e) := by
      cases e with
      | inl i => exact measurable_ordered_torus_tree src dst u v b i
      | inr j => exact measurable_pi_apply j
    exact (measurable_snd.comp hg').prodMk
      ((measurable_of_countable (orderedTorusMomentum δ)).comp (measurable_fst.comp hg'))
  letI : Fintype (ScalarProbes ext) := Fintype.ofFinite _
  let mk := fun q => ownersAt owner kind ij ext (k q)
  have hcost (N : V → ℕ) (f : PathPositions c d N) :
      Integrable (G N f) (μ.prod ν) ∧ (∫ y, ‖G N f y‖ ∂μ.prod ν) ≤ W * ∏ w, D w * (|g|/m)^(N w) := by
    let L := fun w q => pathComponent (c w) (N w) (f w) (mk q w) (s w) m (p w)
    let F := fun w q => pathSymbol (c w) (N w) (f w) (mk q w) (s w) (t w) m g σ (p w) δ
    choose R hR using fun q => pathComponent_labels f s m p (mk q)
    apply dominated_torus_graph_absolute kind ij T (measurable_ordered_torus_tree src dst u v b)
      hh hδ ha hm hσ M L (fun w q => pathComponent_valid (f w) (mk q w) (s w) hm (p w) (hM w))
      F (fun w q => pathSymbol_bound (f w) (mk q w) (s w) (t w) hm g hσ (p w) δ)
      (fun w => pathSymbol_measurable (f w) (fun i q => mk q w i) (ownersAt_borel owner kind ij ext hk w)
        (s w) (t w) hm g hσ (fun _ => p w) measurable_const δ)
      (fun q => (R q).trans (ownersEquiv owner kind ij ext (k q)))
    intro q e
    let i := (ownersEquiv owner kind ij ext (k q)).symm (.inl e)
    have he := hR q ((R q).symm i)
    rw [Equiv.apply_symm_apply] at he
    exact he.trans (ownersEquiv_frequency owner kind ij ext (k q) e)
  have hb (N : V → ℕ) := pathMajorant_bound c hr W D hD
    (fun f : PathPositions c d N => ∫ y, ‖G N f y‖ ∂μ.prod ν) (fun f => (hcost N f).2)
  exact ⟨fun N f => (hcost N f).1,hb,
    hs.of_nonneg_of_le (fun _ => sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _) hb⟩

end UV.SectorPlane.OrderedTwoBandPath
