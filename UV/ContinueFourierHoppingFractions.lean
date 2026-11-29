import UV.ContinueFourierHoppingSum
import UV.ContinueFourierHoppingMeasurable

/-! The auxiliary fractions in the soft phase differences may shift all the
carrier and Gaussian slots together. Absolute bounds survive their averaging
and multiplication by the bounded oriented direction coefficients. -/

noncomputable section
open MeasureTheory UV.SectorPlane
namespace UV

theorem hopping_fraction_average_cost {S Y : Type*} [MeasurableSpace S] [MeasurableSpace Y]
    (μ : Measure S) [IsProbabilityMeasure μ] (ν : Measure Y) [SFinite ν] (F β : S × Y → ℂ)
    (hF : Measurable F) (hβ : Measurable β) (hb : ∀ t, ‖β t‖ ≤ 1) {C : ℝ}
    (hsec : ∀ s, Integrable (fun y => F (s,y)) ν ∧ (∫ y, ‖F (s,y)‖ ∂ν) ≤ C) :
    let A := fun t => β t*F t
    Integrable A (μ.prod ν) ∧ (∫ t, ‖A t‖ ∂μ.prod ν) ≤ C ∧
      Integrable (fun y => ∫ s, A (s,y) ∂μ) ν ∧ (∫ y, ‖∫ s, A (s,y) ∂μ‖ ∂ν) ≤ C := by
  intro A
  have hA : Measurable A := hβ.mul hF
  have hp t : ‖A t‖ ≤ ‖F t‖ := by
    rw [show A t=β t*F t from rfl,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb _)
  have hI (s) : Integrable (fun y => A (s,y)) ν :=
    (hsec s).1.norm.mono' (hA.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun y => hp (s,y))
  have hB s : (∫ y, ‖A (s,y)‖ ∂ν) ≤ C :=
    (integral_mono (hI s).norm (hsec s).1.norm (fun y => hp (s,y))).trans (hsec s).2
  have hInt : Integrable A (μ.prod ν) := by
    apply (integrable_prod_iff hA.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hI,?_⟩
    exact (integrable_const C).mono' hA.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun s => by rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]; exact hB s)
  have hcost : (∫ t, ‖A t‖ ∂μ.prod ν) ≤ C := by
    rw [integral_prod _ hInt.norm]
    simpa using integral_mono hInt.integral_norm_prod_left (integrable_const C) hB
  refine ⟨hInt,hcost,hInt.integral_prod_right,?_⟩
  apply (integral_mono hInt.integral_prod_right.norm hInt.swap.integral_norm_prod_left
    (fun y => norm_integral_le_integral_norm _)).trans
  rw [←integral_prod _ hInt.swap.norm]
  exact (integral_prod_swap (μ := μ) (ν := ν) (fun t => ‖A t‖)).le.trans hcost

private theorem fraction_slice {S Q Y : Type*} [MeasurableSpace S] [MeasurableSpace Q] [MeasurableSpace Y]
    (A : S × Q → Y → ℂ) (hA : Measurable (fun t : (S × Q) × Y => A t.1 t.2)) (s : S) :
    Measurable (fun t : Q × Y => A (s,t.1) t.2) :=
  hA.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

variable {E V S : Type*} [Fintype E] [DecidableEq E] [Fintype V] [MeasurableSpace S] {n : ℕ} {A : E → Fin n → ℝ}

/-- The straight-link and soft-fraction laws are arbitrary probability laws.
All continuous graph variables retain their original Lebesgue measures. -/
theorem hopping_fourier_graph_fractions {X : Type*} [Fintype X] {N : V → ℕ} (B : WilsonIncidenceBasis A)
    (kind : E → OrderedPhotonKind) (ij : E → Fin 3 × Fin 3) (b : Fin n → OSFourSpace)
    {a m σ g : ℝ} (ha : 0<a) (hm : 0<m) (hσ : 0<σ) (M : ℕ) (μ : Measure S) [IsProbabilityMeasure μ]
    (L : (v : V) → S × (B.Chord → OSFourSpace) → HoppingFourierLoop (N v))
    (hL : ∀ v z, (L v z).valid m M)
    (hMeas : ∀ v, Measurable (fun t : (S × (B.Chord → OSFourSpace)) × (ℝ × Spatial) => (L v t.1).word g σ t.2))
    (R : ∀ z, HoppingFourierMark (L · z) ≃ HoppingScalarEnd kind ⊕ X)
    (hr : ∀ z (e : HoppingScalarEnd kind), let i := (R z).symm (.inl e)
      ((L i.1 z).time i.2.1).marks.get i.2.2 = hoppingScalarFrequency kind (B.flow b z.2) e)
    (β : S × ((B.Chord → OSFourSpace) × (V → ℝ × Spatial)) → ℂ) (hβ : Measurable β) (hb : ∀ z, ‖β z‖ ≤ 1) :
    let G := fun s => hoppingFourierGraph B kind ij b a g σ (fun v q => L v (s,q))
    let F := fun y => ∫ s, β (s,y)*G s y ∂μ
    Integrable F ∧ (∫ y, ‖F y‖) ≤ (∏ c : B.Chord, ∫ p, (kind c).envelope a p) *
      ∏ v, hoppingFourierBudget m g hσ M * (|g|/m)^(N v) := by
  intro G F
  have hW : Measurable (fun q => hoppingFourierPhotonWord kind ij a (B.flow b q)) :=
    Complex.continuous_ofReal.measurable.comp (Finset.measurable_prod _ fun e _ =>
      (((kind e).measurable_softLine _).mul ((kind e).measurable_projector _ _)).comp (B.measurable_flow b e))
  let Y := (B.Chord → OSFourSpace) × (V → ℝ × Spatial)
  letI : SigmaFinite (volume : Measure Y) :=
    @Measure.prod.instSigmaFinite _ _ _ _ (inferInstance : SigmaFinite (volume : Measure (B.Chord → OSFourSpace)))
      _ _ (inferInstance : SigmaFinite (volume : Measure (V → ℝ × Spatial)))
  let U := fun t : S × Y => G t.1 t.2
  have hG : Measurable U := by
    change Measurable (fun z : S × Y => hoppingFourierPhotonWord kind ij a (B.flow b z.2.1) *
      ∏ v, (L v (z.1,z.2.1)).word g σ (z.2.2 v))
    apply (hW.comp (measurable_fst.comp measurable_snd)).mul
    let P := fun (v : V) (z : S × Y) => ((z.1,z.2.1),z.2.2 v)
    have hP (v : V) : Measurable (P v) :=
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_pi_apply v).comp (measurable_snd.comp measurable_snd))
    let Uv := fun (v : V) (t : S × Y) => (L v (P v t).1).word g σ (P v t).2
    have hUv (v : V) : Measurable (Uv v) := (hMeas v).comp (hP v)
    exact Finset.measurable_prod (f := Uv) Finset.univ fun v _ => hUv v
  let C := (∏ c : B.Chord, ∫ p, (kind c).envelope a p) *
    ∏ v, hoppingFourierBudget m g hσ M * (|g|/m)^(N v)
  have hSection (s : S) : Integrable (fun y => U (s,y)) ∧ (∫ y, ‖U (s,y)‖) ≤ C := by
    let Ls := fun v q => L v (s,q)
    have hM (v : V) := fraction_slice (fun z => (L v z).word g σ) (hMeas v) s
    exact hopping_fourier_graph_absolute B kind ij b ha hm hσ M Ls (fun v q => hL v (s,q)) hM
      (fun q => R (s,q)) (fun q => hr (s,q))
  exact (hopping_fraction_average_cost μ (volume : Measure Y) U β hG hβ hb hSection).2.2

/-- Summation is still absolute after all shared interpolation averages,
including arbitrary bounded complex mark and soft direction coefficients. -/
theorem hopping_fourier_fractions_all_lengths [DecidableEq V] {X : Type*} [Fintype X] (B : WilsonIncidenceBasis A)
    (kind : E → OrderedPhotonKind) (ij : E → Fin 3 × Fin 3) (b : Fin n → OSFourSpace)
    {a m σ g : ℝ} (ha : 0<a) (hg : 2*|g|<m) (hσ : 0<σ) (M : ℕ) (d : V → ℕ) (μ : Measure S) [IsProbabilityMeasure μ]
    (L : (N : V → ℕ) → HoppingFourierPlacements d N → (v : V) → S × (B.Chord → OSFourSpace) → HoppingFourierLoop (N v))
    (hL : ∀ N f v z, (L N f v z).valid m M)
    (hMeas : ∀ N f v, Measurable (fun t : (S × (B.Chord → OSFourSpace)) × (ℝ × Spatial) => (L N f v t.1).word g σ t.2))
    (R : ∀ N f z, HoppingFourierMark (L N f · z) ≃ HoppingScalarEnd kind ⊕ X)
    (hr : ∀ N f z (e : HoppingScalarEnd kind), let i := (R N f z).symm (.inl e)
      ((L N f i.1 z).time i.2.1).marks.get i.2.2 = hoppingScalarFrequency kind (B.flow b z.2) e)
    (β : (N : V → ℕ) → HoppingFourierPlacements d N → S × ((B.Chord → OSFourSpace) × (V → ℝ × Spatial)) → ℂ)
    (hβ : ∀ N f, Measurable (β N f)) (hb : ∀ N f z, ‖β N f z‖ ≤ 1) :
    let G := fun N f s => hoppingFourierGraph B kind ij b a g σ (fun v q => L N f v (s,q))
    let F := fun N f y => ∫ s, β N f (s,y)*G N f s y ∂μ
    (∀ N f, Integrable (F N f)) ∧ Summable (fun N : V → ℕ => ∑ f : HoppingFourierPlacements d N, ∫ y, ‖F N f y‖) := by
  classical
  intro G F
  have hm : 0<m := by linarith [abs_nonneg g]
  have hcost N f := hopping_fourier_graph_fractions B kind ij b ha hm hσ M μ (L N f)
    (hL N f) (hMeas N f) (R N f) (hr N f) (β N f) (hβ N f) (hb N f)
  refine ⟨fun N f => (hcost N f).1,?_⟩
  apply hopping_fourier_allocations_summable d (div_nonneg (abs_nonneg g) hm.le)
    ((div_lt_one hm).mpr (by linarith [abs_nonneg g])) (fun _ => hoppingFourierBudget m g hσ M)
    (fun _ => hopping_fourier_budget_nonneg hm _ hσ _) _ _
    (fun _ _ => integral_nonneg fun _ => norm_nonneg _) (fun N f => (hcost N f).2)

end UV
