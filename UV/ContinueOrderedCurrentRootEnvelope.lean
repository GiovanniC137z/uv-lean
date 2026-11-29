import UV.ContinueOrderedEnvelopeRouting

/-! The stronger longitudinal numerator in the continuum rooted gauge.
Its square is absorbed by the actual spatial denominator, uniformly in
frequency and momentum. The graph estimate uses all independent chords. -/

noncomputable section

open MeasureTheory Finset
open scoped BigOperators

namespace UV.SectorPlane

def rootedCoulombEnvelope (a : ℝ) (z : ℝ × Spatial) : ℝ :=
  (1+‖z.2‖)^2 * orderedCoulombEnvelope a z

theorem rooted_coulomb_formula (a : ℝ) (z : ℝ × Spatial) :
    rootedCoulombEnvelope a z = Real.exp (-(2*a*‖z.2‖))*(1+‖z.2‖)^2*(min 1 ‖z.2‖)^2 /
        (‖z.2‖^2*(1+|z.1|)^2) := by
  unfold rootedCoulombEnvelope orderedCoulombEnvelope
  ring

private theorem rooted_spatial_ratio (x : ℝ) : (1+x)^2 ≤ 4*max 1 (x^2) := by
  nlinarith [le_max_left (1:ℝ) (x^2),le_max_right (1:ℝ) (x^2),sq_nonneg (1-x)]

theorem rooted_coulomb_domination (a : ℝ) (z : ℝ × Spatial) :
    0 ≤ rootedCoulombEnvelope a z ∧ rootedCoulombEnvelope a z ≤
      4*(1+z.1^2)⁻¹*Real.exp (-(2*a*‖z.2‖)) := by
  refine ⟨mul_nonneg (sq_nonneg _) (ordered_envelopes_nonneg a z).2,?_⟩
  rw [rootedCoulombEnvelope,ordered_coulomb_envelope_eq]
  split_ifs with hz
  · simp only [mul_zero]; positivity
  · let r := ‖z.2‖
    have hr : 0 < max 1 (r^2) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hω : 0 < 1+z.1^2 := by positivity
    have htime : 1+z.1^2 ≤ (1+|z.1|)^2 := by nlinarith [abs_nonneg z.1,sq_abs z.1]
    have hs : (1+r)^2/(max 1 (r^2)) ≤ 4 := (div_le_iff₀ hr).mpr (rooted_spatial_ratio r)
    have hp := mul_le_mul hs (inv_anti₀ hω htime) (inv_nonneg.mpr (sq_nonneg _)) (by norm_num : (0:ℝ) ≤ 4)
    exact (show (1+r)^2*(Real.exp (-(2*a*r))/max 1 (r^2)/(1+|z.1|)^2) =
        ((1+r)^2/max 1 (r^2)*((1+|z.1|)^2)⁻¹)*Real.exp (-(2*a*r)) by ring).le.trans
      (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)

def OrderedPhotonKind.rootEnvelope (kind : OrderedPhotonKind) (a : ℝ) (p : OSFourSpace) : ℝ :=
  match kind with
  | .transverse => orderedTransverseEnvelope a (orderedPhotonChart p)
  | .coulomb => rootedCoulombEnvelope a (orderedPhotonChart p)

theorem OrderedPhotonKind.root_line_bounds (kind : OrderedPhotonKind) {a : ℝ} (ha : 0 < a) :
    Measurable (kind.rootEnvelope a) ∧ Integrable (kind.rootEnvelope a) ∧
      ∀ p, 0 ≤ kind.rootEnvelope a p ∧ kind.rootEnvelope a p ≤ 4 := by
  cases kind with
  | transverse => exact ⟨OrderedPhotonKind.transverse.measurable a,OrderedPhotonKind.transverse.integrable ha,
      fun p => ⟨(ordered_envelopes_nonneg _ _).1,((ordered_envelopes_le_one ha.le (orderedPhotonChart p)).1.trans (by norm_num))⟩⟩
  | coulomb =>
    have hm : Measurable (rootedCoulombEnvelope a) :=
      ((measurable_const.add measurable_snd.norm).pow_const _).mul (measurable_orderedCoulombEnvelope a)
    have hS : Integrable (fun k : Spatial => Real.exp (-(2*a*‖k‖))) := by
      simpa only [pow_zero,one_mul] using (UV.integrable_norm_pow_exp (E := Spatial) (μ := volume) (by positivity : 0<2*a) 0)
    have hI : Integrable (rootedCoulombEnvelope a) := by
      apply ((integrable_inv_one_add_sq.const_mul 4).mul_prod hS).mono' hm.aestronglyMeasurable
      exact ae_of_all _ fun p => (Real.norm_of_nonneg (rooted_coulomb_domination a p).1).le.trans (rooted_coulomb_domination a p).2
    refine ⟨hm.comp orderedPhotonChart.measurable,ordered_photon_chart_preserving.integrable_comp_of_integrable hI,?_⟩
    · intro p
      let z := orderedPhotonChart p
      refine ⟨(rooted_coulomb_domination a z).1,(rooted_coulomb_domination a z).2.trans ?_⟩
      have hi : (1+z.1^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg z.1])
      have he : Real.exp (-(2*a*‖z.2‖)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      exact (mul_le_of_le_one_right (by positivity) he).trans (by linarith)

theorem rooted_routed_integrable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ} {A : E → Fin n → ℝ}
    (B : WilsonIncidenceBasis A) (kind : E → OrderedPhotonKind) {a : ℝ} (ha : 0 < a) (b : Fin n → OSFourSpace) :
    Integrable (fun q => ∏ e, (kind e).rootEnvelope a (B.flow b q e))
      (Measure.pi fun _ : B.Chord => volume) := by
  classical
  have hc := fun e => (kind e).root_line_bounds ha
  apply ((Integrable.fintype_prod (fun c : B.Chord => (hc c).2.1)).const_mul ((4:ℝ)^B.tree.card)).mono'
    (Finset.measurable_prod _ fun e _ => (hc e).1.comp (B.measurable_flow b e)).aestronglyMeasurable
  apply ae_of_all
  intro q
  simp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (prod_nonneg fun e _ => ((hc e).2.2 _).1)]
  rw [←Fintype.prod_subtype_mul_prod_subtype (fun e => e ∈ B.tree)]
  rw [show Subtype.fintype (fun e => e ∈ B.tree) = Finset.Subtype.fintype B.tree from Subsingleton.elim _ _]
  simp only [B.tree_flow,B.chord_flow]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun (c : B.Chord) _ => ((hc c.val).2.2 (q c)).1)
  simpa only [prod_const,card_univ,Fintype.card_coe] using
    prod_le_prod (s := univ) (fun (e : B.tree) _ => ((hc e.val).2.2 (B.onTree b q e)).1) (fun e _ => ((hc e.val).2.2 (B.onTree b q e)).2)

end UV.SectorPlane
