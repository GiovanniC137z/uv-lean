import UV.ContinueFourierHoppingTorusGraph
import UV.ContinueFourierHoppingSum

/-! The solved grounded tree routes the (integer spatial, real temporal)
transfers through all open and closed charged components. The polynomial
placement count is summable at fixed electric order. -/

noncomputable section
open MeasureTheory UV.SectorPlane
open scoped Matrix
namespace UV

variable {J V : Type*} [Fintype J] [Fintype V] {n : ℕ}

theorem measurable_ordered_torus_tree (src dst : Fin n → Option (Fin n)) (u v : J → Option (Fin n))
    (b : Fin n → OrderedTorusTransfer) (i : Fin n) :
    Measurable (fun q => orderedTorusTreeFlow src dst u v b q i) := by
  classical
  let M := orderedIntegerIncidence src dst
  let D := orderedIntegerIncidence u v
  let K := fun w : J → OrderedHopWinding => fun j : Fin 3 =>
    (M⁻¹ *ᵥ ((fun k => (b k).1 j)-D *ᵥ (fun k => w k j))) i
  apply Measurable.prodMk
  · exact (measurable_of_countable K).comp (measurable_pi_lambda _ fun j => measurable_fst.comp (measurable_pi_apply j))
  · simp only [Matrix.mulVec,dotProduct,Pi.sub_apply]
    fun_prop

/-- At any fixed positive widths, all allocations and hop lengths of all
charged lines can be summed after joint integration and summation over
the independent photon transfers and every closed charged four-momentum.
Every open charged momentum is fixed by its entering endpoint. -/
theorem hopping_torus_graph_summable [DecidableEq V] {c : V → Bool} {X : Type*} [Fintype X]
    (src dst : Fin n → Option (Fin n)) (u v : J → Option (Fin n)) (b : Fin n → OrderedTorusTransfer)
    (kind : Fin n ⊕ J → OrderedPhotonKind) (ij : Fin n ⊕ J → Fin 3 × Fin 3)
    {δ : Fin 3 → ℝ} {d a m σ g : ℝ} (hd : 0<d) (hδ : ∀ i, d ≤ δ i)
    (ha : 0<a) (hg : 2*|g|<m) (hσ : 0<σ) (M : ℕ) (r : V → ℕ)
    (L : (N : V → ℕ) → HoppingFourierPlacements r N → (w : V) → (J → OrderedTorusTransfer) → HoppingFourierComponent (c w) (N w))
    (hL : ∀ N f w q, (L N f w q).valid m M)
    (hMeas : ∀ N f w, Measurable (fun z : (J → OrderedTorusTransfer) × hoppingFourierSpace (c w) =>
      (L N f w z.1).word δ g σ z.2))
    (R : ∀ N f q, HoppingComponentMark (L N f · q) ≃ HoppingScalarEnd kind ⊕ X)
    (hr : ∀ N f q (i : HoppingScalarEnd kind), hoppingComponentFrequency (L N f · q) ((R N f q).symm (.inl i)) =
      if i.2 then (hoppingTorusRoute (orderedTorusTreeFlow src dst u v b) q i.1).2
      else -(hoppingTorusRoute (orderedTorusTreeFlow src dst u v b) q i.1).2) :
    let μ := Measure.pi (fun _ : J => orderedTorusTransferMeasure)
    let ν := Measure.pi (fun w => hoppingFourierMeasure (c w))
    let G := fun N f => hoppingTorusGraph kind ij (orderedTorusTreeFlow src dst u v b) δ a g σ (L N f)
    (∀ N f, Integrable (G N f) (μ.prod ν)) ∧
      Summable (fun N : V → ℕ => ∑ f : HoppingFourierPlacements r N, ∫ z, ‖G N f z‖ ∂μ.prod ν) := by
  classical
  intro μ ν G
  have hm : 0<m := by linarith [abs_nonneg g]
  have hcost N f := hopping_torus_graph_absolute kind ij (orderedTorusTreeFlow src dst u v b)
    (measurable_ordered_torus_tree src dst u v b) hd hδ ha hm hσ M (L N f) (hL N f) (hMeas N f) (R N f) (hr N f)
  refine ⟨fun N f => (hcost N f).1,?_⟩
  apply hopping_fourier_allocations_summable r (div_nonneg (abs_nonneg g) hm.le)
    ((div_lt_one hm).mpr (by linarith [abs_nonneg g]))
    (fun w => hoppingComponentBudget (c w) m g (fun i => hd.trans_le (hδ i)) hσ M)
    (fun w => hopping_component_budget_nonneg _ hm _ _ hσ _) _ _
    (fun _ _ => integral_nonneg fun _ => norm_nonneg _) (fun N f => (hcost N f).2)

end UV
