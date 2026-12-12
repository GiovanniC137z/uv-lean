import UV.PhysicalOpenFourier

/-! A dominated version of the torus graph bound. The measured symbols can
contain the final zero-link multiplier, the open-line parity selector and
the even logarithm coefficient. Their unmasked slot products need only
serve as pointwise bounds. -/

noncomputable section
open MeasureTheory UV.SectorPlane
namespace UV

variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V]

theorem dominated_torus_graph_absolute {c : V → Bool} {N : V → ℕ} {X : Type*} [Fintype X]
    (kind : I ⊕ J → OrderedPhotonKind) (ij : I ⊕ J → Fin 3 × Fin 3)
    (T : (J → OrderedTorusTransfer) → I → OrderedTorusTransfer) (hT : ∀ i, Measurable (T · i))
    {δ : Fin 3 → ℝ} {d a m σ g : ℝ} (hd : 0<d) (hδ : ∀ i, d ≤ δ i)
    (ha : 0<a) (hm : 0<m) (hσ : 0<σ) (M : ℕ)
    (L : (v : V) → (J → OrderedTorusTransfer) → HoppingFourierComponent (c v) (N v))
    (hL : ∀ v q, (L v q).valid m M)
    (F : (v : V) → (J → OrderedTorusTransfer) → hoppingFourierSpace (c v) → ℂ)
    (hF : ∀ v q x, ‖F v q x‖ ≤ ‖(L v q).word δ g σ x‖)
    (hMeas : ∀ v, Measurable (fun z : (J → OrderedTorusTransfer) × hoppingFourierSpace (c v) =>
      F v z.1 z.2))
    (R : ∀ q, HoppingComponentMark (L · q) ≃ HoppingScalarEnd kind ⊕ X)
    (hr : ∀ q (i : HoppingScalarEnd kind), hoppingComponentFrequency (L · q) ((R q).symm (.inl i)) =
      if i.2 then (hoppingTorusRoute T q i.1).2 else -(hoppingTorusRoute T q i.1).2) :
    let μ := Measure.pi (fun _ : J => orderedTorusTransferMeasure)
    let ν := Measure.pi (fun v => hoppingFourierMeasure (c v))
    let G := wilsonJointFactors (fun q => hoppingTorusPhotonWord kind ij δ a (hoppingTorusRoute T q)) F
    Integrable G (μ.prod ν) ∧ (∫ z, ‖G z‖ ∂μ.prod ν) ≤ hoppingTorusPhotonBudget kind δ d a *
      ∏ v, hoppingComponentBudget (c v) m g (fun i => hd.trans_le (hδ i)) hσ M * (|g|/m)^(N v) := by
  classical
  intro μ ν G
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
  have hF' (v q) : Integrable (F v q) (hoppingFourierMeasure (c v)) ∧
      (∫ x, ‖F v q x‖ ∂hoppingFourierMeasure (c v)) ≤ C v * ∏ j, ((L v q).time j).weight := by
    have h := (L v q).absolute_cost hm hσ (fun i => hd.trans_le (hδ i)) g (hL v q)
    have hi := h.1.norm.mono' ((hMeas v).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (hF v q))
    exact ⟨hi,(integral_mono hi.norm h.1.norm (hF v q)).trans h.2⟩
  have hi (q) : Integrable (fun x => G (q,x)) ν :=
    (Integrable.fintype_prod_dep (fun v => (hF' v q).1)).const_mul (W q)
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
        (Finset.prod_le_prod (fun _ _ => integral_nonneg fun _ => norm_nonneg _) (fun v _ => (hF' v q).2))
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
