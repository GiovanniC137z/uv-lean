import UV.ThermalFinishCharged
import UV.ContinueOrderedTorusProduct

/-! Joint absolute estimates for genuine charged Fourier words at
variable width. Both ends of each scalar photon are located among the
actual interval marks before its two frequency weights are used. -/
noncomputable section
open MeasureTheory Real
namespace UV.SectorPlane.Instantaneous

variable {J : Type*} [Fintype J] {n : ℕ}

abbrev PhotonSpace (J : Type*) := J → OrderedTorusTransfer
abbrev ChargedSpace (V : Type*) := V → hoppingFourierSpace true

local instance : SigmaFinite (hoppingFourierMeasure true) := inferInstanceAs
  (SigmaFinite ((volume : Measure ℝ).prod (Measure.count : Measure OrderedHopWinding)))

def graphMeasure (J V : Type*) [Fintype J] [Fintype V] :=
  (Measure.pi (fun _ : J => orderedTorusTransferMeasure)).prod (Measure.pi (fun _ : V => hoppingFourierMeasure true))

instance (J V : Type*) [Fintype J] [Fintype V] : SigmaFinite (graphMeasure J V) := by
  unfold graphMeasure; infer_instance

/-- Each independent charged circulation and each photon chord costs
at most two inverse powers of the shared depth. No domination assumption
on the integrand is required. -/
theorem graph_cost (V X : Type*) [Fintype V] [Fintype X]
    (kind : Fin n ⊕ J → OrderedPhotonKind) {δ : Fin 3 → ℝ} {d κ m : ℝ}
    (hd : 0<d) (hδ : ∀ i, d ≤ δ i) (hκ : 0<κ) (hm : 0<m) (g : ℝ) (M : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r : Depth) (N : V → ℕ) (ij : Fin n ⊕ J → Fin 3 × Fin 3)
      (T : PhotonSpace J → Fin n → OrderedTorusTransfer), (∀ i, Measurable (T · i)) →
      ∀ L : (v : V) → PhotonSpace J → HoppingFourierComponent true (N v),
      (∀ v q, (L v q).valid m M) →
      (∀ v, Measurable (fun z : PhotonSpace J × hoppingFourierSpace true =>
        (L v z.1).word δ g (sqrt (κ*(r:ℝ))) z.2)) →
      ∀ R : ∀ q, HoppingComponentMark (L · q) ≃ HoppingScalarEnd kind ⊕ X,
      (∀ q (i : HoppingScalarEnd kind), hoppingComponentFrequency (L · q) ((R q).symm (.inl i)) =
        if i.2 then (hoppingTorusRoute T q i.1).2 else -(hoppingTorusRoute T q i.1).2) →
      let G := hoppingTorusGraph kind ij T δ r g (sqrt (κ*(r:ℝ))) L
      Integrable G (graphMeasure J V) ∧
        (∫ z, ‖G z‖ ∂graphMeasure J V) ≤ B*(1+(r:ℝ)⁻¹)^(2*Fintype.card V+2*Fintype.card J) *
          ∏ v, (|g|/m)^(N v) := by
  classical
  obtain ⟨A,hA,hcharged⟩ := charged_cost hκ (fun i => hd.trans_le (hδ i)) hm g M
  obtain ⟨B,hB,hph⟩ := ordered_torus_graph_chord_budget (fun i => kind (.inl i)) (fun j => kind (.inr j)) hd hδ
  refine ⟨A^Fintype.card V*B,by positivity,?_⟩
  intro r N ij T hT L hL hMeas R hr G
  let a := (r:ℝ)
  let σ := sqrt (κ*a)
  let μ := Measure.pi (fun _ : J => orderedTorusTransferMeasure)
  let ν := Measure.pi (fun _ : V => hoppingFourierMeasure true)
  have hi : Integrable G (μ.prod ν) := (hopping_torus_graph_absolute kind ij T hT hd hδ
    r.2.1 hm (sqrt_pos.mpr (mul_pos hκ r.2.1)) M L hL hMeas R hr).1
  let F := fun v q => (L v q).word δ g σ
  let W := fun q => hoppingTorusPhotonWord kind ij δ a (hoppingTorusRoute T q)
  let C := fun v => A*(1+a⁻¹)^2*(|g|/m)^(N v)
  let H := fun q : PhotonSpace J => ∏ j, (kind (.inr j)).torusLine δ a (q j)
  have hF (v q) := hcharged r (L v q) (hL v q)
  have hC v : 0 ≤ C v := by dsimp [C]; positivity
  let E := fun q => ∫ x, ‖G (q,x)‖ ∂ν
  have hE (q) : 0 ≤ E q := integral_nonneg fun _ => norm_nonneg _
  have hbound (q) : E q ≤ (∏ v, C v) * ((∏ i, (kind (.inl i)).torusLine δ a (T q i))*H q) := by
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
      _ = _ := mul_comm _ _
  have hme : AEStronglyMeasurable E μ := hi.norm.aestronglyMeasurable.integral_prod_right'
  have hphoton := hph r r.2.1 r.2.2 T (fun q => (E q:ℂ)) (∏ v, C v)
    (Finset.prod_nonneg (fun v _ => hC v)) (Complex.continuous_ofReal.comp_aestronglyMeasurable hme)
    (ae_of_all _ fun q => by rw [Complex.norm_real,Real.norm_of_nonneg (hE q)]; exact hbound q)
  refine ⟨hi,?_⟩
  change (∫ z, ‖G z‖ ∂μ.prod ν) ≤ _
  rw [integral_prod _ hi.norm]
  have ht := hphoton.2
  simp only [Complex.norm_real,Real.norm_of_nonneg (hE _)] at ht
  apply ht.trans_eq
  simp only [C,a,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,pow_add,←pow_mul]
  ring

end UV.SectorPlane.Instantaneous
