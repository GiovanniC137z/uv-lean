import UV.HeatLinkMixedJet
import UV.HeatLinkSoftNovClosed

/-! Every soft photon gains its own momentum factor. We take mixed
differences on the unrestricted momentum chart and apply the exact
constant-field Ward identities to the integrated vertex. -/
noncomputable section
open MeasureTheory Real Set UV.SectorPlane
open scoped Classical Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks.Soft
local instance instMeasurableSpaceHeatLinkEachLeg : MeasurableSpace DiracMatrix := borel _
local instance instBorelSpaceHeatLinkEachLeg : BorelSpace DiracMatrix := ⟨rfl⟩
local instance instSecondCountableTopologyHeatLinkEachLeg : SecondCountableTopology (UnitVector K) :=
  inferInstanceAs (SecondCountableTopology (↥{u : K | ‖u‖=1}))
variable {r : ℕ} {σ m v C : ℝ}

theorem mixed_ward_bound (S : Finset (Fin r)) (F : Field r) (h : Mixed true S.card C F)
    (hw : ∀ i∈S,∀ q : Q r,q i=0 → (∫ k,F q k)=0) (p : Q r) :
    ‖∫ k,F p k‖ ≤ C * ∏ i∈S,w (p i) := by
  induction S using Finset.induction_on generalizing C F p with
  | empty =>
    rw [Finset.prod_empty,mul_one]
    exact (norm_integral_le_integral_norm _).trans ((h.cap p).mass rfl).2
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi] at h
    let q := p-Pi.single i (p i)
    have hq : q i = 0 := by simp [q]
    have hq' : q+Pi.single i (p i)=p := sub_add_cancel ..
    have he (z : Q r) : (∫ k,step i (p i) F z k) = (∫ k,F (z+Pi.single i (p i)) k) - ∫ k,F z k :=
      integral_sub ((h.cap _).mass rfl).1 ((h.cap _).mass rfl).1
    have hz (j) (hj : j∈S) (z : Q r) (hz : z j=0) : (∫ k,step i (p i) F z k)=0 := by
      have hn : j ≠ i := by rintro rfl; contradiction
      have hh := hw j (Finset.mem_insert_of_mem hj)
      rw [he,hh _ (by simp [Pi.single_eq_of_ne hn,hz]),hh z hz,sub_zero]
    have prod : (∏ j∈S,w (q j)) = ∏ j∈S,w (p j) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hn : j ≠ i := by rintro rfl; contradiction
      simp [q,Pi.single_eq_of_ne hn]
    have hh := ih _ (h.2 i (p i)) hz q
    rw [he,hq',hw i (Finset.mem_insert_self ..) q hq,sub_zero,prod,mul_assoc] at hh
    rw [Finset.prod_insert hi]
    exact hh

theorem jet_cap (hv : 0<v) (hσ : 0<σ) (u : Fin r → UnitVector K) (p : Q r)
    (S : Finset (Fin r)) (hS : S.Nonempty) :
    Measurable (massJet v σ u p S) ∧ Integrable (massJet v σ u p S) := by
  obtain ⟨_,_,H⟩ := mixed_jet 0 hv hσ S hS
  have h := (H v le_rfl u).cap p
  exact ⟨h.meas,(h.mass rfl).1⟩

/-- Ward cancellation holds for the entire derivative of the inverse,
including the single-photon case. There the primitive has a nonzero
asymptote which is removed before applying translation invariance. -/
theorem massJet_ward (hv : 0<v) (hσ : 0<σ) (u : Fin r → UnitVector K) (p : Q r)
    (T : Finset (Fin r)) (i : Fin r) (hi : i∈T) (hp : p i=0) :
    (∫ k,massJet v σ u p T k) = 0 := by
  let S := T.erase i
  have he : insert i S=T := Finset.insert_erase hi
  obtain ⟨hg,hI⟩ := jet_cap hv hσ u p T ⟨i,hi⟩
  have hd (k t) := massJet_flat_derivative u p hv hσ i hp k t S (Finset.notMem_erase i T)
  simp only [he] at hd
  rcases S.eq_empty_or_nonempty with h|h
  · have hn : Integrable (normalizedHeatMultiplier hσ hv) volume := (normalizedHeatMultiplier hσ hv).integrable
    have hz : (v:ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hv.ne')
    have hiR : Integrable (fun k => massJet v σ u p S k - (v:ℂ)⁻¹ • (1:M)) := by
      rw [h]
      simp only [empty_jet hv hσ]
      apply (hn.smul (((v:ℂ)^2)⁻¹)).congr (ae_of_all _ fun k => ?_)
      change ((v:ℂ)^2)⁻¹ • ((v:ℂ)^2 • resolventRemainder v σ k) = resolventRemainder v σ k
      exact inv_smul_smul₀ hz _
    exact flat_integral_zero (u i) _ _ _ hiR hI hg hd
  · exact flat_integral_zero (u i) (massJet v σ u p S) _ 0
      (by simpa only [sub_zero] using (jet_cap hv hσ u p S h).2) hI hg hd

def jetDensity (m σ : ℝ) (u : Fin r → UnitVector K) (p : Q r) (v : ℝ) (k : K) :=
  massJet (max m v) σ u p Finset.univ k

private theorem mass_integrable (hm : 0<m) (B : ℝ) :
    Integrable (fun v : ℝ => B*v⁻¹^2) (volume.restrict (Ioi m)) := by
  have hi : Integrable (fun v : ℝ => v^(-2:ℝ)) (volume.restrict (Ioi m)) :=
    integrableOn_Ioi_rpow_of_lt (show (-2:ℝ)< -1 by norm_num) hm
  apply (hi.const_mul B).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  change B*v^(-2:ℝ) = B*v⁻¹^2
  rw [rpow_neg (hm.trans hv).le,rpow_two,inv_pow]

private theorem mass_majorant {μ : Measure ℝ} [SFinite μ] {g : ℝ → ℝ}
    (hg : Integrable g μ) (F : ℝ → K → M) (hF : Measurable (Function.uncurry F)) (D : ℝ)
    (hs : ∀ᵐ v ∂μ, Cap true (g v) (F v))
    (ht : ∀ᵐ v ∂μ, ‖∫ k,F v k‖ ≤ g v * D) :
    Integrable (Function.uncurry F) (μ.prod volume) ∧
      ‖∫ v, (∫ k,F v k) ∂μ‖ ≤ (∫ v,g v ∂μ)*D := by
  have hI : Integrable (Function.uncurry F) (μ.prod volume) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
    refine ⟨hs.mono fun _ hv => (hv.mass rfl).1,?_⟩
    apply hg.mono' hF.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards [hs] with v hv
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (hv.mass rfl).2
  refine ⟨hI,(norm_integral_le_integral_norm _).trans ?_⟩
  rw [←integral_mul_const]
  exact integral_mono_ae hI.integral_prod_left.norm (hg.mul_const D) ht

private theorem measured_section (T : Finset (Fin r)) (hm : 0<m) (hσ : 0<σ)
    (u : Fin r → UnitVector K) (p : Q r) :
    Measurable (fun z : ℝ × K => massJet (max m z.1) σ u p T z.2) := by
  have hh : Measurable (fun z : ℝ × K => ((u,p),z)) := measurable_const.prodMk measurable_id
  simpa only [Function.comp_def] using (massJet_measurable hm hσ T).comp hh

private theorem integrated_field (T : Finset (Fin r)) (hm : 0<m) (F : ℝ → Field r)
    (B : ℝ)
    (hf : ∀ p,Measurable (fun z : ℝ × K => F (max m z.1) p z.2))
    (H : ∀ v,m≤v → Mixed true T.card (B*v⁻¹^2) (F v))
    (hw : ∀ v,m≤v → ∀ i∈T,∀ p : Q r,p i=0 → (∫ k,F v p k)=0) (p : Q r) :
    Integrable (Function.uncurry (fun v => F (max m v) p)) ((volume.restrict (Ioi m)).prod volume) ∧
    ‖∫ v in Ioi m, ∫ k,F (max m v) p k‖ ≤ (∫ v in Ioi m,B*v⁻¹^2) * ∏ i∈T,w (p i) := by
  refine mass_majorant (mass_integrable hm B) (fun v => F (max m v) p) (hf p) (∏ i∈T,w (p i)) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' : m≤v := le_of_lt hv
    rw [max_eq_right hv']
    exact (H v hv').cap p
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv' : m≤v := le_of_lt hv
  rw [max_eq_right hv']
  exact mixed_ward_bound T _ (H v hv') (hw v hv') p

/-- Absolute convergence in the mass and charged momentum simultaneously,
and a separate small factor for every external momentum, after cancellation. -/
theorem integrated_massJet_soft (hr : 0<r) (hm : 0<m) (hσ : 0<σ) :
    ∃ C : ℝ,0≤C ∧ ∀ (u : Fin r → UnitVector K) (p : Q r),
      Integrable (Function.uncurry (jetDensity m σ u p)) ((volume.restrict (Ioi m)).prod volume) ∧
      ‖∫ v in Ioi m, ∫ k,jetDensity m σ u p v k‖ ≤ C * ∏ i,w (p i) := by
  let T := (Finset.univ : Finset (Fin r))
  have ht : T.Nonempty := ⟨⟨0,hr⟩,Finset.mem_univ _⟩
  obtain ⟨B,hB,H⟩ := mixed_jet T.card hm hσ T ht
  refine ⟨∫ v in Ioi m,B*v⁻¹^2,integral_nonneg (fun v => mul_nonneg hB (sq_nonneg _)),fun u p => ?_⟩
  exact integrated_field T hm (fun v q => massJet v σ u q T) B (measured_section T hm hσ u)
    (fun v hv => H v hv u) (fun v hv i hi q hq =>
      massJet_ward (hm.trans_le hv) hσ u q T i hi hq) p

end UV.HeatLinkMarks.Soft
