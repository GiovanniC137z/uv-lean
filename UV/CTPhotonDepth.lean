import UV.CTDepthCost
import UV.CTRootedTorus

/-! Costs of the transverse and Coulomb lines after the time gauge
change, including every harmonic projection and every bridge. -/
noncomputable section
namespace UV.SectorPlane
open MeasureTheory Finset Real
open scoped ENNReal

variable {δ : Fin 3 → ℝ} {d : ℝ}

theorem ct_photon_line_cost (kind : OrderedPhotonKind) (hd : 0<d) (hδ : ∀ i, d ≤ δ i) :
    CTCost (fun r => ∫ x, kind.torusLine δ (r.val/2) x ∂orderedTorusTransferMeasure) := by
  cases kind with
  | transverse =>
    refine ⟨π*(26/d*(exp d/d^2)),2,by positivity,fun r => ?_⟩
    have hr := r.2.1
    have b := (ordered_torus_spatial_chord_budgets hd hδ (half_pos hr)).1
    dsimp only
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (OrderedPhotonKind.transverse.torusLine_nonneg _ _))
      (OrderedPhotonKind.transverse.torusLine_measurable _ _).aestronglyMeasurable,orderedTorusTransferMeasure,
      lintegral_prod _ (OrderedPhotonKind.transverse.torusLine_measurable _ _).ennreal_ofReal.aemeasurable,
      lintegral_count]
    simp only [OrderedPhotonKind.torusLine,(ordered_torus_photon_time hd hδ (r.val/2) _).1,ENNReal.tsum_mul_left]
    apply (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)) (mul_le_mul_of_nonneg_left b (zero_le (ENNReal.ofReal π)))).trans
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ π),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 26/d),two_mul,add_halves]
    rw [ENNReal.toReal_ofReal (by positivity)]
    have h := exp_le_exp.mpr (mul_le_of_le_one_left hd.le r.2.2)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right h (sq_nonneg _)) (by positivity)) pi_pos.le).trans_eq
    field_simp
  | coulomb =>
    refine ⟨2*(26/d^2*d⁻¹),1,by positivity,fun r => ?_⟩
    have hr := r.2.1
    have b := (ordered_torus_spatial_chord_budgets hd hδ (half_pos hr)).2
    dsimp only
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (OrderedPhotonKind.coulomb.torusLine_nonneg _ _))
      (OrderedPhotonKind.coulomb.torusLine_measurable _ _).aestronglyMeasurable,orderedTorusTransferMeasure,
      lintegral_prod _ (OrderedPhotonKind.coulomb.torusLine_measurable _ _).ennreal_ofReal.aemeasurable,
      lintegral_count]
    simp only [OrderedPhotonKind.torusLine,(ordered_torus_photon_time hd hδ (r.val/2) _).2,ENNReal.tsum_mul_left]
    apply (ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ⊤)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)) (mul_le_mul_of_nonneg_left b (zero_le (2 : ℝ≥0∞)))).trans
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ 26/d^2),
      show 2*(r.val/2) = r.val by ring,pow_one]
    rw [ENNReal.toReal_ofReal (by positivity)]
    norm_num
    field_simp
    exact le_rfl

private def ctGaugePrice (v : ℝ) (r : CTDepth) :=
  max 1 ((((1+2*v)+(1+v⁻¹))*(1+(r.val/2)⁻¹))^2)

private theorem gauge_price_nn (v : ℝ) (r : CTDepth) : 0 ≤ ctGaugePrice v r :=
  zero_le_one.trans (le_max_left _ _)

private theorem gauge_price {v : ℝ} (hv : 0<v) : CTCost (ctGaugePrice v) := by
  let A := ((1+2*v)+(1+v⁻¹))
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨1+(A*3)^2,2,by positivity,fun r => ?_⟩
  have h : 1 ≤ r.val⁻¹ := (one_le_inv₀ r.2.1).mpr r.2.2
  have ht : 1 + (r.val/2)⁻¹ ≤ 3*r.val⁻¹ := by rw [inv_div,div_eq_mul_inv]; linarith
  rw [add_mul,one_mul,← mul_pow]
  apply max_le
  · exact (one_le_pow₀ h).trans (le_add_of_nonneg_right (sq_nonneg _))
  · refine (pow_le_pow_left₀ (a:=A*(1+(r.val/2)⁻¹)) (by have := r.2.1; positivity)
      ((mul_le_mul_of_nonneg_left ht ha).trans_eq (mul_assoc A 3 r.val⁻¹).symm) 2).trans
      (le_add_of_nonneg_left (sq_nonneg _))


theorem ct_photon_word_cost {J : Type*} [Fintype J] {n : ℕ} {v₀ : ℝ}
    (c : GradedGaugeCutoff v₀) (hv : 0<v₀) (hd : 0<d) (hδ : ∀ i, d ≤ δ i)
    (src dst : Fin n → Option (Fin n)) (u v : J → Option (Fin n)) (b : Fin n → OrderedTorusTransfer)
    (tree : Fin n → GradedPhotonLine) (chord : J → GradedPhotonLine) :
    CTCost (fun r => ∫ q, ‖gradedPhotonWord c δ r.val src dst u v b tree chord q‖
      ∂Measure.pi fun _ : J => orderedTorusTransferMeasure) := by
  let K := ctGaugePrice v₀
  let D := fun j (r : CTDepth) => (chord j).kind.torusLine δ (r.val/2)
  let A := fun j (r : CTDepth) => ∫ y, D j r y ∂orderedTorusTransferMeasure
  have ck := gauge_price hv
  have nk := gauge_price_nn v₀
  have cd (j : J) : CTCost (A j) := ct_photon_line_cost _ hd hδ
  have nd (j : J) (r : CTDepth) : 0 ≤ A j r :=
    integral_nonneg ((chord j).kind.torusLine_nonneg _ _)
  let T := fun r => (K r * (d^2)⁻¹)^n
  have nt (r) : 0 ≤ T r := pow_nonneg (mul_nonneg (nk r) (by positivity)) _
  have ct : CTCost T := (ck.mul (.const _) nk (fun _ => by positivity)).pow
    (fun r => mul_nonneg (nk r) (by positivity)) _
  have cc := CTCost.prod univ (F:=fun j r => K r * A j r) (fun j => ck.mul (cd j) nk (nd j))
    (fun j r => mul_nonneg (nk r) (nd j r))
  refine (ct.mul cc nt (fun r => prod_nonneg fun j _ => mul_nonneg (nk r) (nd j r))).mono ?_
  intro r
  have hr := r.2.1
  have hi := (graded_photon_graph_integrable c hv hr hd δ hδ src dst u v b tree chord).2
  have hi' := (Integrable.fintype_prod (fun j => ((chord j).kind.torusLine_integrable hd hδ
    (half_pos hr)).const_mul (K r))).const_mul (T r)
  refine (integral_mono hi.norm hi' ?_).trans_eq ?_
  · intro q
    let X := orderedTorusTreeFlow src dst u v b q
    have ht (i : Fin n) : |(tree i).value c δ r.val (X i)| ≤ K r * (d^2)⁻¹ := by
      apply ((tree i).domination c hv hr δ _).trans
      apply mul_le_mul_of_nonneg_left _ (nk r)
      obtain ⟨h₁,h₂⟩ := ordered_torus_bridge_bound hd hδ (half_pos hr).le (X i).1 (X i).2
      dsimp [OrderedPhotonKind.torusLine]; split <;> assumption
    have htree : (∏ i, |(tree i).value c δ r.val (X i)|) ≤ T r :=
      (prod_le_prod (s:=univ) (fun i _ => abs_nonneg _) (fun i _ => ht i)).trans_eq
        (by simp [T])
    simp only [gradedPhotonWord,Complex.norm_real,Real.norm_eq_abs,abs_mul,Finset.abs_prod]
    exact mul_le_mul htree (prod_le_prod (fun _ _ => abs_nonneg _)
      (fun j _ => (chord j).domination c hv hr δ (q j))) (prod_nonneg fun _ _ => abs_nonneg _) (nt r)
  · rw [integral_const_mul,integral_fintype_prod_eq_prod (fun j x => K r * D j r x)]
    simp only [integral_const_mul,A]

end UV.SectorPlane
