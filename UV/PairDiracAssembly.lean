import UV.PairDiracMatrixElements

/-! Joint integration over a finite family of vertices. The
integration spaces may differ, so charged open and closed sources
can participate in the same graph. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {X V : Type} [Fintype V] {Y : V → Type} [∀ i,MeasurableSpace (Y i)]
    {μ : ∀ i,Measure (Y i)} [∀ i,SigmaFinite (μ i)]
    {H : ∀ i,X → Y i → ℂ}

def assemble (H : ∀ i,X → Y i → ℂ) (x : X) (y : ∀ i,Y i) := ∏ i,H i x (y i)

theorem vertex_bound [MeasurableSpace X] (h : ∀ i,Bound (μ i) (H i)) :
    Bound (Measure.pi μ) (assemble H) := by
  choose C hc hb using (fun i => (h i).2)
  refine ⟨?_,∏ i,C i,Finset.prod_nonneg fun i _ => hc i,fun x => ?_⟩
  · unfold Function.uncurry assemble
    exact Finset.measurable_prod _ fun i _ =>
      (h i).1.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  · refine ⟨Integrable.fintype_prod_dep (fun i => (hb i x).1),?_⟩
    simp only [assemble,norm_prod]
    rw [integral_fintype_prod_eq_prod (fun i y => ‖H i x y‖)]
    exact Finset.prod_le_prod (fun _ _ => integral_nonneg fun _ => norm_nonneg _)
      (fun i _ => (hb i x).2)

theorem vertex_limit [TopologicalSpace X] (h : ∀ i,Limit (μ i) (H i)) :
    Limit (Measure.pi μ) (assemble H) := by
  unfold Limit assemble
  have he (x : X) := integral_fintype_prod_eq_prod (μ:=μ) (fun i y => H i x y)
  simp_rw [he]
  exact continuous_finset_prod _ fun i _ => h i

end UV.PairPlane.Diagonal
