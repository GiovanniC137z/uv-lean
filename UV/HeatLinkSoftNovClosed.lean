import UV.HeatLinkSoftNovSewing
import UV.ContinueWilsonHardPhoton

/-! Finite continuum photon sewing from an individual soft Ward estimate
at each complete vertex. Source and target fibers remain distinct for
self-contractions. Each end carries its own positive-height readout. -/
noncomputable section
namespace UV.HeatLinkMarks
open MeasureTheory Real UV.SectorPlane

def softLeg (a : ℝ) (p : OSFourSpace) := exp (-(a*‖p‖))*min 1 ‖p‖

private theorem softLeg_nonneg (a : ℝ) (p : OSFourSpace) : 0≤softLeg a p :=
  mul_nonneg (exp_pos _).le (le_min zero_le_one (norm_nonneg _))

theorem softLeg_le_norm {a : ℝ} (ha : 0<a) (p : OSFourSpace) : softLeg a p≤‖p‖ :=
  (mul_le_of_le_one_left (le_min zero_le_one (norm_nonneg _))
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le (norm_nonneg _))))).trans (min_le_right ..)

def barePhoton (u v : UnitVector OSFourSpace) (p : OSFourSpace) :=
  wilsonTransverseEntry u v p/‖p‖^2

private theorem contracted_legs_bound (a : ℝ) (u v : UnitVector OSFourSpace) (p : OSFourSpace) :
    |barePhoton u v p| *softLeg a p*softLeg a p ≤ exp (-(2*a*‖p‖)) := by
  by_cases hp : p=0
  · subst p; simp [barePhoton,softLeg]
  have hx := norm_pos_iff.mpr hp
  have hmin := le_min zero_le_one (norm_nonneg p)
  have h := mul_le_mul (wilson_transverse_entry_bound u v p)
    (pow_le_pow_left₀ hmin (min_le_right 1 ‖p‖) 2) (sq_nonneg _) zero_le_one
  rw [one_mul] at h
  rw [barePhoton,abs_div,abs_of_nonneg (sq_nonneg ‖p‖),softLeg]
  rw [show -(2*a*‖p‖) = -(a*‖p‖) + -(a*‖p‖) by ring,exp_add]
  apply (le_of_eq (by ring : _ =
    exp (-(a*‖p‖))*exp (-(a*‖p‖))*(|wilsonTransverseEntry u v p| *(min 1 ‖p‖)^2/‖p‖^2))).trans
  exact mul_le_of_le_one_right (mul_nonneg (exp_pos _).le (exp_pos _).le) ((div_le_one (sq_pos_of_pos hx)).mpr h)

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq V]

/-- Group each internal photon leg by its actual source or target vertex
and each external leg by its unique incident vertex. -/
def vertexLegBudget (a : ℝ) (src dst : E → V) (ext : X → V)
    (q : E → OSFourSpace) (p : X → OSFourSpace) (v : V) :=
  (∏ e with src e=v,softLeg a (q e)) * (∏ e with dst e=v,softLeg a (q e)) *
    ∏ x with ext x=v,softLeg a (p x)

theorem closed_sewing_pointwise (a : ℝ) (src dst : E → V) (ext : X → V)
    (u w : E → UnitVector OSFourSpace) (q : E → OSFourSpace) (p : X → OSFourSpace)
    (A : V → ℂ) (C : V → ℝ) (hC : ∀ v, 0≤C v)
    (hv : ∀ v, ‖A v‖ ≤ C v*vertexLegBudget a src dst ext q p v) :
    ‖(∏ e,((barePhoton (u e) (w e) (q e):ℝ):ℂ))*(∏ v,A v)‖ ≤
      ((∏ v,C v)*(∏ x,softLeg a (p x))) * ∏ e,exp (-(2*a*‖q e‖)) := by
  have hA := Finset.prod_le_prod (s:=Finset.univ) (fun v _ => norm_nonneg _) (fun v _ => hv v)
  simp only [vertexLegBudget,Finset.prod_mul_distrib,Finset.prod_fiberwise] at hA
  have hedge := Finset.prod_le_prod (s:=Finset.univ)
    (fun e _ => mul_nonneg (mul_nonneg (abs_nonneg _) (softLeg_nonneg a (q e))) (softLeg_nonneg a (q e)))
    (fun e _ => contracted_legs_bound a (u e) (w e) (q e))
  simp only [Finset.prod_mul_distrib] at hedge
  simp only [norm_mul,norm_prod,Complex.norm_real,Real.norm_eq_abs]
  have h0 := Finset.prod_nonneg (s:=Finset.univ) (fun e _ => abs_nonneg (barePhoton (u e) (w e) (q e)))
  have h := mul_le_mul_of_nonneg_left hA h0
  have he := mul_le_mul_of_nonneg_left hedge (mul_nonneg (Finset.prod_nonneg (s:=Finset.univ) fun v _ => hC v)
    (Finset.prod_nonneg (s:=Finset.univ) fun x _ => softLeg_nonneg a (p x)))
  exact h.trans ((Eq.trans_le (by ring) he))

variable {h t : ℕ}


/-- Absolute continuum bound for a finite photon-only graph at fixed
external momenta, assuming the stated each-leg estimates for its
complete vertices. Free chords include self-loops and tree transfers may
take exceptional values. The declared bare density has value zero at zero. -/
theorem closed_graph_soft_sewing {a : ℝ} (ha : 0<a) (src dst : (Fin h ⊕ Fin t) → V) (ext : X → V)
    (u w : (Fin h ⊕ Fin t) → UnitVector OSFourSpace) (p : X → OSFourSpace)
    (tree : Fin t → (Fin h → OSFourSpace) → OSFourSpace) (hm : ∀ i,Measurable (tree i))
    (A : V → (Fin h → OSFourSpace) → ℂ) (hA : ∀ v,Measurable (A v))
    (C : V → ℝ) (hC : ∀ v, 0≤C v)
    (hv : ∀ z v, ‖A v z‖ ≤ C v*vertexLegBudget a src dst ext (Sum.elim z (fun i => tree i z)) p v) :
    let F := fun z => (∏ e, ((barePhoton (u e) (w e) (Sum.elim z (fun i => tree i z) e) : ℝ) : ℂ)) * ∏ v,A v z
    Integrable F ∧ (∫ z,‖F z‖) ≤ ((∏ v,C v)*(∏ x,softLeg a (p x))) *
      (∫ k : OSFourSpace,exp (-(2*a*‖k‖)))^h := by
  intro F
  let K := (∏ v,C v)*(∏ x,softLeg a (p x))
  have hK : 0≤K := mul_nonneg (Finset.prod_nonneg (s:=Finset.univ) fun v _ => hC v) (Finset.prod_nonneg fun x _ => softLeg_nonneg ..)
  let g := fun k : OSFourSpace => exp (-(2*a*‖k‖))
  let f := fun z : Fin h→OSFourSpace => ∏ i,g (z i)
  have hi : Integrable f := Integrable.fintype_prod (fun _ : Fin h => (continuum_soft_edge_budgets ha).2.2.2)
  have he (e : (Fin h ⊕ Fin t)) : Measurable (fun z => Sum.elim z (fun i => tree i z) e) := by
    cases e with
    | inl i => exact measurable_pi_apply i
    | inr i => exact hm i
  have hmF : Measurable F := (Finset.measurable_prod _ (fun e _ => Complex.continuous_ofReal.measurable.comp
    (((wilson_transverse_entry_measurable (u e) (w e)).comp (he e)).div ((he e).norm.pow_const 2)))).mul
    (Finset.measurable_prod _ (fun v _ => hA v))
  have hpt (z) : ‖F z‖ ≤ K*f z := by
    apply (closed_sewing_pointwise a src dst ext u w _ p _ C hC (hv z)).trans
    rw [Fintype.prod_sum_type]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => (exp_pos _).le)
      (Finset.prod_le_one (fun _ _ => (exp_pos _).le) fun _ _ => exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) (norm_nonneg _))))) hK
  have hI := (hi.const_mul K).mono' hmF.aestronglyMeasurable (ae_of_all _ hpt)
  refine ⟨hI,(integral_mono hI.norm (hi.const_mul K) hpt).trans_eq ?_⟩
  rw [integral_const_mul,integral_fintype_prod_volume_eq_pow g,Fintype.card_fin]

/-- The coefficient multiplying the external momentum squared is
independent of both the external momentum and the tree routing. -/
theorem closed_two_point_quadratic {a : ℝ} (ha : 0<a) (src dst : Fin h ⊕ Fin t → V)
    (ext : Fin 2 → V) (u w : Fin h ⊕ Fin t → UnitVector OSFourSpace) (k : OSFourSpace)
    (tree : Fin t → (Fin h → OSFourSpace) → OSFourSpace) (hm : ∀ i,Measurable (tree i))
    (A : V → (Fin h → OSFourSpace) → ℂ) (hA : ∀ v,Measurable (A v))
    (C : V → ℝ) (hC : ∀ v, 0≤C v)
    (hv : ∀ z v, ‖A v z‖ ≤ C v*vertexLegBudget a src dst ext (Sum.elim z (fun i => tree i z)) ![k,-k] v) :
    ‖∫ z, (∏ e, ((barePhoton (u e) (w e) (Sum.elim z (fun i => tree i z) e) : ℝ) : ℂ)) * ∏ v,A v z‖ ≤
      ((∏ v,C v)*(∫ q : OSFourSpace,exp (-(2*a*‖q‖)))^h)*‖k‖^2 := by
  have H := (closed_graph_soft_sewing ha src dst ext u w ![k,-k] tree hm A hA C hC hv).2
  apply (norm_integral_le_integral_norm _).trans (H.trans ?_)
  have hprod : (∏ i : Fin 2, softLeg a (![k,-k] i)) ≤ ‖k‖^2 := by
    simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [pow_two]
    exact mul_le_mul (softLeg_le_norm ha k) ((softLeg_le_norm ha (-k)).trans_eq (norm_neg k))
      (softLeg_nonneg ..) (norm_nonneg _)
  have hc := mul_le_mul_of_nonneg_left hprod (Finset.prod_nonneg (s:=Finset.univ) fun v _ => hC v)
  exact (mul_le_mul_of_nonneg_right hc (pow_nonneg (integral_nonneg fun _ => (exp_pos _).le) h)).trans_eq (by ring)

end UV.HeatLinkMarks
