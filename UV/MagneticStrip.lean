import UV.MagneticCompact

/-! With unit residual weight a strip of positive width forces
divergence in the continuum. The opposite line suffices on the lattice. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace UV.MagneticReturn

theorem strip_diverges :
    ¬ Integrable (fun p : ℝ × ℝ => response p.1 p.2) ((volume : Measure ℝ).prod volume) := by
  obtain ⟨δ,hδ,R,b⟩ := opposite_strip
  intro h
  have hu := h.norm
  have hC : 0 < 2*δ*(2/153) := by positivity
  suffices H : IntegrableOn (fun _ : ℝ => 2*δ*(2/153)) (Ioi R) by
    have hq := (integrableOn_const_iff).mp H
    simp [hδ.ne'] at hq
  refine hu.integral_prod_left.integrableOn.mono' aestronglyMeasurable_const ?_
  filter_upwards [ae_restrict_mem (s:=Ioi R) measurableSet_Ioi,ae_restrict_of_ae hu.prod_right_ae]
    with k hk hx
  have a : R ≤ |k| := (le_of_lt hk).trans (le_abs_self _)
  let S := Ioo (-δ-k) (δ-k)
  have m : (∫ _ in S, (2/153:ℝ)) = 2*δ*(2/153) := by
    rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [Real.norm_of_nonneg hC.le,←m]
  refine le_trans (integral_mono_ae (integrableOn_const (C:=(2/153:ℝ)) (s:=S)
    (by simp [S])) (hx.integrableOn (s:=S)) ?_) (setIntegral_le_integral hx
      (.of_forall fun _ => norm_nonneg _))
  filter_upwards [ae_restrict_mem (s:=S) measurableSet_Ioo] with l hl
  exact b k l a (abs_lt.mpr ⟨by linarith [hl.1],by linarith [hl.2]⟩)

theorem opposite_line_diverges :
    ¬ Summable (fun z : ℤ => response (z:ℝ) (-(z:ℝ))) := by
  obtain ⟨δ,hδ,R,b⟩ := opposite_strip
  intro h
  have h0 := (h.comp_injective Int.ofNat_injective).tendsto_atTop_zero
  have h1 := h0.norm
  rw [norm_zero] at h1
  obtain ⟨n,hn,hs⟩ := ((tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop R)).and (h1.eventually_lt_const (by norm_num : (0:ℝ)<2/153))).exists
  have ht := b n (-n) (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hn) (by simpa using hδ)
  simp only [Function.comp_apply,Real.norm_eq_abs] at hs
  exact ht.not_gt hs

end UV.MagneticReturn
