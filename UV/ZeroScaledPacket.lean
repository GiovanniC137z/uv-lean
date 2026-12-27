import UV.ZeroPlaneMatrix

/-! A summable frequency envelope for a small perturbation of a
smooth Fourier column. Interpolation uses the actual scaled lattice
estimate in dimension four. Six powers give two powers in the sum. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.FurtherCurvatureShell UV.CellSpectrum
namespace UV.RelativeSoft

set_option maxHeartbeats 1500000

variable (D : ChordFrame)

theorem sampled_packet :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : ℝ, 0 < w → w ≤ 1 →
      Summable (fun k => normalPacketWeight (w • D.mom k)) ∧
      (∑' k, normalPacketWeight (w • D.mom k)) ≤ B * (w^4)⁻¹ := by
  obtain ⟨B,hB,h⟩ := normal_lattice_scaled_packet_shifts D.reciprocal
  refine ⟨B,hB,fun w hw hw' => ?_⟩
  let g := fun k : OSFourSpace => normalPacketWeight (w • k)
  have hg : Measurable g := by unfold g normalPacketWeight; fun_prop
  have hh : Integrable g (normalLatticeMeasure D.reciprocal) ∧
      (∫ k, g k ∂normalLatticeMeasure D.reciprocal) ≤ B * (w^4)⁻¹ := by
    simpa only [add_zero] using h w hw hw' 0
  let f := fun k : NormalReciprocalLattice D.reciprocal => g k
  have hi : Integrable f Measure.count :=
    (integrable_map_measure hg.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp hh.1
  have he : (∫ k, g k ∂normalLatticeMeasure D.reciprocal) = ∑' k, f k := by
    rw [normalLatticeMeasure,integral_map measurable_subtype_coe.aemeasurable hg.aestronglyMeasurable]
    simpa only [f,measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul]
      using integral_countable' hi
  rw [he,← (momentum D).tsum_eq f] at hh
  exact ⟨(integrable_count_iff.mp hi).of_norm.comp_injective (momentum D).injective,hh.2⟩

theorem two_envelopes {x w C : ℝ} (hw : 0 < w) (hc : 0 ≤ C) (q : OSFourSpace)
    (hs : x ≤ C * w^6) (ht : x ≤ C * normalPacketWeight q) :
    x ≤ 64 * C * w^6 * normalPacketWeight (w • q) := by
  unfold normalPacketWeight at *
  rw [norm_smul,Real.norm_of_nonneg hw.le,← div_eq_mul_inv]
  have hq := norm_nonneg q
  by_cases h : w*‖q‖ ≤ 1
  · apply hs.trans
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ C * w^6 * (2:ℝ)^6 := by gcongr; linarith
      _ = _ := by ring
  · apply ht.trans
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ C * (2*w*(1+‖q‖))^6 := by gcongr; linarith
      _ = _ := by ring

theorem sampled_smallness :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w C : ℝ, 0 < w → w ≤ 1 → 0 ≤ C → ∀ f : TorusMode → ℝ,
      (∀ k, 0 ≤ f k) → (∀ k, f k ≤ C * w^6) →
      (∀ k, f k ≤ C * normalPacketWeight (D.mom k)) →
      Summable f ∧ ∑' k, f k ≤ B*C*w^2 := by
  obtain ⟨B,hB,h⟩ := sampled_packet D
  refine ⟨64*B,by positivity,fun w C hw hw' hc f hn hs ht => ?_⟩
  obtain ⟨hi,hk⟩ := h w hw hw'
  have hj := hi.mul_left (64 * C * w^6)
  have hq k := two_envelopes hw hc (D.mom k) (hs k) (ht k)
  have hf := hj.of_nonneg_of_le hn hq
  refine ⟨hf,(hf.tsum_le_tsum hq hj).trans ?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 64*C*w^6)).trans_eq
    (by field_simp)

end UV.RelativeSoft