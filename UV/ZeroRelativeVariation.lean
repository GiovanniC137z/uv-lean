import UV.ZeroRelativeCost

/-! The full real-charge determinant comparison in units where
the heat width is at most one. There is no expansion in the charge,
and no cutoff on either the photon background or the spin matrix. -/

noncomputable section
open Real UV.HeatLinkMarks UV.WilsonCharge
namespace UV.RelativeSoft.Chord

variable (D : ChordFrame) {m : ℝ} (hm : 0 < m)

include hm

set_option maxHeartbeats 1200000

theorem source_gap (b c : Background) (e : ℝ) {T L w : ℝ} (hL : 0 ≤ L)
    (hl : L ≤ T) (hb : b.R ≤ T) (hc : c.R ≤ T) (hs : b.σ = c.σ)
    (ht : (b.σ^2)⁻¹ ≤ T) (hw : 0 < w) (hw' : w ≤ 1)
    (hf : ∀ x, ‖b.A x - c.A x‖ ≤ L*w^6) :
    ‖source D m b e-source D m c e‖ ≤
      ((sampled_smallness D).choose * (relativeCost m e + relativeCost m 0)) * T^15 * w^2 := by
  have hK := (sampled_smallness D).choose_spec.1
  have h (t : ℝ) : ‖total D m b 0 t - total D m c 0 t‖ ≤
      (sampled_smallness D).choose * (relativeCost m t * T^15) * w^2 :=
    (total_gap D hm b c hs hL hw hw' hf t).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (comparison_le hm b c t hL hl hb hc hs ht) hK) (sq_nonneg w))
  unfold source
  rw [sub_sub_sub_comm]
  exact (norm_sub_le ..).trans ((add_le_add (h e) (h 0)).trans_eq (by ring))

theorem determinant_gap (e : ℝ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (b c : Background) (T L w : ℝ), 0 ≤ L →
      L ≤ T → b.R ≤ T → c.R ≤ T → b.σ = c.σ → (b.σ^2)⁻¹ ≤ T →
      0 < w → w ≤ 1 → (∀ x, ‖b.A x-c.A x‖ ≤ L*w^6) →
      ‖chordDet D b.hs e m b.ha.continuous-chordDet D c.hs e m c.ha.continuous‖ ≤
        A * exp (B/b.σ^4) * T^15 * w^2 := by
  obtain ⟨B,hB,h⟩ := source_margin D hm
  have hK := (sampled_smallness D).choose_spec.1
  have he := relativeCost_nonneg hm e
  have hz := relativeCost_nonneg hm 0
  refine ⟨3 * ((sampled_smallness D).choose * (relativeCost m e + relativeCost m 0)),B,
    by positivity,hB,?_⟩
  intro b c T L w hL hl hb hc hs ht hw hw' hf
  rw [source_value D b hm e,source_value D c hm e]
  have hh : margin (source D m c e) ≤ B/b.σ^4 := by rw [hs]; exact h c e
  exact (restored_lipschitz hh (h b e)).trans
    ((mul_le_mul_of_nonneg_left (source_gap D hm b c e hL hl hb hc hs ht hw hw' hf)
      (by positivity : 0 ≤ 3*exp (B/b.σ^4))).trans_eq (by ring))

end UV.RelativeSoft.Chord