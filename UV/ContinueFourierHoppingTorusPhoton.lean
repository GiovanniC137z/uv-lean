import UV.ContinueFourierHoppingPhoton
import UV.ContinueFourierHoppingComponent
import UV.ContinueOrderedTorusTree

/-! Both endpoint weights on an instantaneous internal edge, with any
remaining scalar probes left at their actual external frequencies. The
original photon propagators omit the zero spatial harmonic. -/

noncomputable section
open MeasureTheory

namespace UV.SectorPlane

def torusCarrierWeight (kind : OrderedPhotonKind) (ν : ℝ) : ℝ :=
  match kind with
  | .transverse => 1
  | .coulomb => ((1+|ν|)⁻¹)^2

theorem torusCarrierWeight_pos (kind : OrderedPhotonKind) (ν : ℝ) : 0 < torusCarrierWeight kind ν := by
  cases kind <;> unfold torusCarrierWeight <;> positivity

def OrderedPhotonKind.torusBare (kind : OrderedPhotonKind) (δ : Fin 3 → ℝ) (a : ℝ) (x : OrderedTorusTransfer) :=
  (kind.torusLine δ a x)/torusCarrierWeight kind x.2

theorem torus_bare_formula (δ : Fin 3 → ℝ) (a : ℝ) (x : OrderedTorusTransfer) :
    OrderedPhotonKind.coulomb.torusBare δ a x = if x.1=0 then 0 else
      Real.exp (-(2*a*‖orderedTorusMomentum δ x.1‖))/‖orderedTorusMomentum δ x.1‖^2 := by
  unfold OrderedPhotonKind.torusBare OrderedPhotonKind.torusLine orderedTorusCoulomb torusCarrierWeight
  split_ifs
  · exact zero_div _
  · have hn : 1+|x.2| ≠ 0 := by positivity
    simp [div_eq_mul_inv,mul_assoc,mul_comm,hn]

theorem OrderedPhotonKind.torusBare_nonneg (kind : OrderedPhotonKind) (δ : Fin 3 → ℝ) (a : ℝ) (x : OrderedTorusTransfer) :
    0 ≤ kind.torusBare δ a x := div_nonneg (kind.torusLine_nonneg _ _ _) (torusCarrierWeight_pos _ _).le

theorem OrderedPhotonKind.measurable_torusBare (kind : OrderedPhotonKind) (δ : Fin 3 → ℝ) (a : ℝ) :
    Measurable (kind.torusBare δ a) := by
  apply (kind.torusLine_measurable _ _).div
  cases kind <;> dsimp only [torusCarrierWeight] <;> fun_prop

def OrderedPhotonKind.torusProjected (kind : OrderedPhotonKind) (δ : Fin 3 → ℝ) (a : ℝ) (i j : Fin 3)
    (x : OrderedTorusTransfer) : ℝ :=
  kind.torusBare δ a x * match kind with
    | .transverse => orderedSpatialProjector i j (orderedTorusMomentum δ x.1)
    | .coulomb => 1

theorem OrderedPhotonKind.measurable_torusProjected (kind : OrderedPhotonKind) (δ : Fin 3 → ℝ) (a : ℝ)
    (i j : Fin 3) : Measurable (kind.torusProjected δ a i j) := by
  apply (kind.measurable_torusBare _ _).mul
  cases kind
  · exact (measurable_of_countable (fun k => orderedSpatialProjector i j (orderedTorusMomentum δ k))).comp measurable_fst
  · exact measurable_const

theorem OrderedPhotonKind.torus_projected_bound (kind : OrderedPhotonKind) (δ : Fin 3 → ℝ) (a : ℝ)
    (i j : Fin 3) (x : OrderedTorusTransfer) : |kind.torusProjected δ a i j x| ≤ kind.torusBare δ a x := by
  unfold torusProjected
  rw [abs_mul,abs_of_nonneg (kind.torusBare_nonneg _ _ _)]
  apply mul_le_of_le_one_right (kind.torusBare_nonneg _ _ _)
  cases kind
  · exact ordered_spatial_projector_bound _ _ _
  · exact abs_one.le

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] {c : V → Bool} {N : V → ℕ}

abbrev HoppingComponentMark (L : (v : V) → HoppingFourierComponent (c v) (N v)) :=
  (v : V) × (j : Fin (N v+if c v then 2 else 1)) × Fin ((L v).time j).marks.length

def hoppingComponentFrequency (L : (v : V) → HoppingFourierComponent (c v) (N v)) (i : HoppingComponentMark L) : ℝ :=
  ((L i.1).time i.2.1).marks.get i.2.2

theorem hopping_component_routed_weights (L : (v : V) → HoppingFourierComponent (c v) (N v))
    (kind : E → OrderedPhotonKind) (q : E → OrderedTorusTransfer)
    (R : HoppingComponentMark L ≃ HoppingScalarEnd kind ⊕ X)
    (hr : ∀ i : HoppingScalarEnd kind, hoppingComponentFrequency L (R.symm (.inl i)) =
      if i.2 then (q i.1).2 else -(q i.1).2) :
    (∏ v, ∏ j, ((L v).time j).weight) ≤ ∏ e, torusCarrierWeight (kind e) (q e).2 := by
  classical
  let w := fun i : HoppingComponentMark L => (1+|hoppingComponentFrequency L i|)⁻¹
  have h (i : HoppingComponentMark L) : 0 ≤ w i ∧ w i ≤ 1 :=
    ⟨inv_nonneg.mpr (by positivity),inv_le_one_of_one_le₀ (by linarith [abs_nonneg (hoppingComponentFrequency L i)])⟩
  have he : (∏ v, ∏ j, ((L v).time j).weight) = ∏ i : HoppingComponentMark L, w i := by
    simp only [w,HoppingCarrierSlot.weight,hopping_weight_by_index,Fintype.prod_sigma,hoppingComponentFrequency]
  rw [he,←R.symm.prod_comp w,Fintype.prod_sum_type]
  apply (mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => (h _).1)
    (Finset.prod_le_one (fun i _ => (h _).1) (fun i _ => (h _).2))).trans_eq
  rw [Fintype.prod_prod_type,← Fintype.prod_subtype_mul_prod_subtype (fun e => kind e = .coulomb)]
  have hrest : (∏ e : {e : E // ¬kind e=.coulomb}, torusCarrierWeight (kind e) (q e).2)=1 := by
    apply Finset.prod_eq_one
    rintro ⟨e,he⟩ _
    cases hk : kind e
    · rfl
    · exact (he hk).elim
  rw [hrest,mul_one]
  apply Finset.prod_congr rfl
  intro e _
  simp [w,hr,e.property,torusCarrierWeight,sq]

end UV.SectorPlane
