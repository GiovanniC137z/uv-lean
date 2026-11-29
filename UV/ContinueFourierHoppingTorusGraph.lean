import UV.ContinueFourierHoppingTorusPhoton
import UV.ContinueWilsonGraphHopSum

/-! Joint absolute bounds on the rectangular spatial torus. Tree lines may
be bridges fixed by the endpoint data. Closed circulations alone carry an
independent charged frequency and reciprocal-lattice momentum. -/

noncomputable section
open MeasureTheory UV.SectorPlane
namespace UV

variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V]

def hoppingTorusRoute (T : (J → OrderedTorusTransfer) → I → OrderedTorusTransfer)
    (q : J → OrderedTorusTransfer) : I ⊕ J → OrderedTorusTransfer := Sum.elim (T q) q

def hoppingTorusPhotonWord (kind : I ⊕ J → OrderedPhotonKind) (ij : I ⊕ J → Fin 3 × Fin 3)
    (δ : Fin 3 → ℝ) (a : ℝ) (p : I ⊕ J → OrderedTorusTransfer) : ℂ :=
  ((∏ e, (kind e).torusProjected δ a (ij e).1 (ij e).2 (p e) : ℝ):ℂ)

def hoppingTorusGraph {c : V → Bool} {N : V → ℕ} (kind : I ⊕ J → OrderedPhotonKind)
    (ij : I ⊕ J → Fin 3 × Fin 3) (T : (J → OrderedTorusTransfer) → I → OrderedTorusTransfer)
    (δ : Fin 3 → ℝ) (a g σ : ℝ)
    (L : (v : V) → (J → OrderedTorusTransfer) → HoppingFourierComponent (c v) (N v)) :=
  wilsonJointFactors (fun q => hoppingTorusPhotonWord kind ij δ a (hoppingTorusRoute T q))
    (fun v q => (L v q).word δ g σ)

def hoppingTorusPhotonBudget (kind : I ⊕ J → OrderedPhotonKind) (δ : Fin 3 → ℝ) (d a : ℝ) :=
  ((d^2)⁻¹)^(Fintype.card I) * ∏ j, ∫ p, (kind (.inr j)).torusLine δ a p ∂orderedTorusTransferMeasure

/-- A simultaneous fixed-box bound on open and closed charged components,
including zero hops on an open line, and on all internal photon modes. R
locates the signed scalar ends among the actual marks; extra exterior marks
can have any frequency. -/
theorem hopping_torus_graph_absolute {c : V → Bool} {N : V → ℕ} {X : Type*} [Fintype X]
    (kind : I ⊕ J → OrderedPhotonKind) (ij : I ⊕ J → Fin 3 × Fin 3)
    (T : (J → OrderedTorusTransfer) → I → OrderedTorusTransfer) (hT : ∀ i, Measurable (T · i))
    {δ : Fin 3 → ℝ} {d a m σ g : ℝ} (hd : 0<d) (hδ : ∀ i, d ≤ δ i)
    (ha : 0<a) (hm : 0<m) (hσ : 0<σ) (M : ℕ)
    (L : (v : V) → (J → OrderedTorusTransfer) → HoppingFourierComponent (c v) (N v))
    (hL : ∀ v q, (L v q).valid m M)
    (hMeas : ∀ v, Measurable (fun z : (J → OrderedTorusTransfer) × hoppingFourierSpace (c v) =>
      (L v z.1).word δ g σ z.2))
    (R : ∀ q, HoppingComponentMark (L · q) ≃ HoppingScalarEnd kind ⊕ X)
    (hr : ∀ q (i : HoppingScalarEnd kind), hoppingComponentFrequency (L · q) ((R q).symm (.inl i)) =
      if i.2 then (hoppingTorusRoute T q i.1).2 else -(hoppingTorusRoute T q i.1).2) :
    let μ := Measure.pi (fun _ : J => orderedTorusTransferMeasure)
    let ν := Measure.pi (fun v => hoppingFourierMeasure (c v))
    let G := hoppingTorusGraph kind ij T δ a g σ L
    Integrable G (μ.prod ν) ∧ (∫ z, ‖G z‖ ∂μ.prod ν) ≤ hoppingTorusPhotonBudget kind δ d a *
      ∏ v, hoppingComponentBudget (c v) m g (fun i => hd.trans_le (hδ i)) hσ M * (|g|/m)^(N v) := by
  classical
  intro μ ν G
  let F := fun v q => (L v q).word δ g σ
  let W := fun q => hoppingTorusPhotonWord kind ij δ a (hoppingTorusRoute T q)
  let C := fun v => hoppingComponentBudget (c v) m g (fun i => hd.trans_le (hδ i)) hσ M * (|g|/m)^(N v)
  let H := fun q : J → OrderedTorusTransfer => ∏ j, (kind (.inr j)).torusLine δ a (q j)
  let D := ((d^2)⁻¹)^(Fintype.card I)
  have hP (e : I ⊕ J) : Measurable (fun q => hoppingTorusRoute T q e) := by
    cases e with
    | inl i => exact hT i
    | inr j => exact measurable_pi_apply _
  have hW : Measurable W := Complex.continuous_ofReal.measurable.comp (Finset.measurable_prod _ fun e _ =>
    ((kind e).measurable_torusProjected _ _ _ _).comp (hP e))
  have hG : Measurable G := wilson_factors_measurable hW hMeas
  have hH : Integrable H μ := Integrable.fintype_prod (fun j : J => (kind (.inr j)).torusLine_integrable hd hδ ha)
  have hF (v q) := (L v q).absolute_cost hm hσ (fun i => hd.trans_le (hδ i)) g (hL v q)
  have hi (q) : Integrable (fun x => G (q,x)) ν :=
    (Integrable.fintype_prod_dep (fun v => (hF v q).1)).const_mul (W q)
  have hC v : 0 ≤ C v := mul_nonneg (hopping_component_budget_nonneg _ hm _ _ hσ M)
    (pow_nonneg (div_nonneg (abs_nonneg _) hm.le) _)
  have hbound (q) : (∫ x, ‖G (q,x)‖ ∂ν) ≤ H q * (D*∏ v, C v) := by
    let p := hoppingTorusRoute T q
    let B := fun e => (kind e).torusBare δ a (p e)
    let mass := fun v => ∏ j, ((L v q).time j).weight
    have hbare : ‖W q‖ ≤ ∏ e, B e := by
      simp only [W,hoppingTorusPhotonWord,Complex.norm_real,norm_prod,Real.norm_eq_abs]
      exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun e _ => (kind e).torus_projected_bound _ _ _ _ _)
    have hb e : 0 ≤ B e := (kind e).torusBare_nonneg _ _ _
    have hweight := hopping_component_routed_weights (L · q) kind p (R q) (hr q)
    change (∫ x, ‖W q * ∏ v, F v q (x v)‖ ∂ν) ≤ _
    simp only [norm_mul,norm_prod,integral_const_mul]
    rw [integral_fintype_prod_eq_prod (fun v x => ‖F v q x‖)]
    calc
      _ ≤ (∏ e, B e) * ∏ v, C v * mass v := mul_le_mul hbare
        (Finset.prod_le_prod (fun _ _ => integral_nonneg fun _ => norm_nonneg _) (fun v _ => (hF v q).2))
        (Finset.prod_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _) (Finset.prod_nonneg fun e _ => hb e)
      _ = ((∏ e, B e)*(∏ v, mass v))*(∏ v, C v) := by rw [Finset.prod_mul_distrib]; ring
      _ ≤ ((∏ e, B e)*∏ e, torusCarrierWeight (kind e) (p e).2)*(∏ v, C v) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hweight (Finset.prod_nonneg fun e _ => hb e))
          (Finset.prod_nonneg fun v _ => hC v)
      _ = ((∏ i, (kind (.inl i)).torusLine δ a (T q i))*H q)*(∏ v, C v) := by
        rw [← Finset.prod_mul_distrib]
        simp only [B,OrderedPhotonKind.torusBare,div_mul_cancel₀ _ (torusCarrierWeight_pos _ _).ne',Fintype.prod_sum_type,p,H,hoppingTorusRoute,Sum.elim_inl,Sum.elim_inr]
      _ ≤ _ := by
        have htree : (∏ i, (kind (.inl i)).torusLine δ a (T q i)) ≤ D := by
          apply (Finset.prod_le_prod (fun i _ => (kind (.inl i)).torusLine_nonneg _ _ _) (fun i _ => ?_)).trans_eq
          · exact ((Finset.prod_const _).trans (by rw [Finset.card_univ]))
          · have h := ordered_torus_bridge_bound hd hδ ha.le (T q i).1 (T q i).2
            cases hk : kind (.inl i) with
            | transverse => exact h.1
            | coulomb => exact h.2
        apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htree
          (Finset.prod_nonneg fun j _ => (kind (.inr j)).torusLine_nonneg _ _ _))
          (Finset.prod_nonneg fun v _ => hC v)).trans_eq
        ring
  have hDom := hH.mul_const (D*∏ v, C v)
  have hInt : Integrable G (μ.prod ν) := by
    apply (integrable_prod_iff hG.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hi,?_⟩
    apply hDom.mono' hG.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    exact ae_of_all _ fun q => by rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]; exact hbound q
  refine ⟨hInt,?_⟩
  rw [integral_prod _ hInt.norm]
  apply (integral_mono hInt.integral_norm_prod_left hDom hbound).trans_eq
  rw [integral_mul_const,show (∫ q,H q ∂μ)=_ from integral_fintype_prod_eq_prod
    (fun j p => (kind (.inr j)).torusLine δ a p)]
  unfold hoppingTorusPhotonBudget
  dsimp only [C,D]
  ring

end UV
