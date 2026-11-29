import UV.ContinueWilsonVisitLengthSpectrum

/-! The length-averaged single-visit diagonal contraction detects exactly
the directional budget for any positive diagonal photon weights. -/

noncomputable section
open MeasureTheory Set Real Filter Finset
open scoped ENNReal Topology
namespace UV

theorem wilson_segment_continuous (m : ℤ) : Continuous (wilsonSegmentMark m) := by
  by_cases h : m=0
  · subst m; simpa only [funext wilson_segment_zero] using Complex.continuous_ofReal
  · simp_rw [funext (wilson_segment_formula h)]
    fun_prop

theorem wilson_segment_nonzero_ae (m : ℤ) : ∀ᵐ h : ℝ, wilsonSegmentMark m h ≠ 0 := by
  by_cases hm : m=0
  · subst m; simp [wilson_segment_zero,ae_iff]
  have hmr : (m:ℝ)≠0 := Int.cast_ne_zero.mpr hm
  rw [ae_iff]
  apply measure_mono_null _ ((Set.countable_range (fun k : ℤ => (k:ℝ)*(2*π)/(m:ℝ))).measure_zero (μ := volume))
  intro h hh
  have hz : wilsonSegmentMark m h=0 := not_ne_iff.mp hh
  have hc := wilson_segment_square hm h
  rw [hz,norm_zero,zero_pow (by decide : 2≠0),mul_zero] at hc
  obtain ⟨k,he⟩ := (cos_eq_one_iff _).mp (by linarith : cos ((m:ℝ)*h)=1)
  exact ⟨k,(div_eq_iff hmr).mpr (he.trans (mul_comm _ _))⟩

private theorem length_integrable {w : ℝ → ℝ} (hw : Integrable w)
    (hs : ∀ h, h ∉ Icc (1:ℝ) 2 → w h=0) (m : ℤ) :
    Integrable (fun h => w h * ‖wilsonSegmentMark m h‖^2) := by
  apply (hw.norm.const_mul 8).mono' (hw.aestronglyMeasurable.mul ((wilson_segment_continuous m).norm.pow 2).aestronglyMeasurable)
  apply ae_of_all
  intro h
  dsimp only [Pi.mul_apply]
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _),mul_comm (8:ℝ)]
  by_cases hI : h∈Icc (1:ℝ) 2
  · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (wilson_segment_window (by rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hI.1)]; exact hI.2 : |h| ≤ 2) m).trans
    apply div_le_self (by norm_num)
    linarith [sq_nonneg (m:ℝ)]
  · simp [hs h hI]

theorem wilson_length_response_pos {w : ℝ → ℝ} (hw : Integrable w) (hw0 : ∀ h, 0≤w h)
    (hs : ∀ h, h ∉ Icc (1:ℝ) 2 → w h=0) (hM : 0<∫ h, w h) (m : ℤ) :
    0 < wilsonLengthResponse w m := by
  have hn (x : ℝ) : 0 ≤ w x*‖wilsonSegmentMark m x‖^2 := mul_nonneg (hw0 x) (sq_nonneg _)
  apply lt_of_le_of_ne (integral_nonneg hn)
  intro he
  have heq := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hn) (length_integrable hw hs m)).mp he.symm
  have hzero : w =ᵐ[volume] 0 := by
    filter_upwards [heq,wilson_segment_nonzero_ae m] with x hx hmark
    exact (mul_eq_zero.mp hx).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr hmark))
  rw [integral_congr_ae hzero] at hM
  simp at hM

theorem wilson_length_two_sided {w : ℝ → ℝ} (hw : Integrable w) (hw0 : ∀ h, 0≤w h)
    (hs : ∀ h, h ∉ Icc (1:ℝ) 2 → w h=0) (hM : 0<∫ h, w h) :
    ∃ c>0, ∀ m : ℤ, c/(1+(m:ℝ)^2) ≤ wilsonLengthResponse w m ∧
      wilsonLengthResponse w m ≤ (8*∫ h, w h)/(1+(m:ℝ)^2) := by
  classical
  let M := ∫ h, w h
  let F := fun m : ℤ => (1+(m:ℝ)^2)*wilsonLengthResponse w m
  have hp (m : ℤ) : 0<F m := mul_pos (by positivity) (wilson_length_response_pos hw hw0 hs hM _)
  have he : ∀ᶠ m : ℤ in cofinite, M < F m := by
    filter_upwards [(wilson_length_high_frequency hw).eventually (lt_mem_nhds (show M < 2*∫ h, w h by dsimp [M]; linarith))] with m hm
    dsimp [F]
    linarith [wilson_length_response_pos hw hw0 hs hM m]
  let bad := Filter.eventually_cofinite.mp he
  let S := insert M (bad.toFinset.image F)
  have hne : S.Nonempty := ⟨M,mem_insert_self _ _⟩
  let c := S.min' hne
  have hc : 0<c := by
    have hx := S.min'_mem hne
    rcases mem_insert.mp hx with h|h
    · change 0 < S.min' hne; rw [h]; exact hM
    · obtain ⟨m,_,heq⟩ := mem_image.mp h; change 0 < S.min' hne; rw [←heq]; exact hp m
  use c,hc
  intro m
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm]
    change c ≤ F m
    by_cases h : M < F m
    · exact (S.min'_le _ (mem_insert_self _ _)).trans h.le
    · apply S.min'_le
      exact mem_insert_of_mem (mem_image.mpr ⟨m,bad.mem_toFinset.mpr h,rfl⟩)
  · change (∫ h, w h*‖wilsonSegmentMark m h‖^2) ≤ _
    have h : (∫ h, w h*(8/(1+(m:ℝ)^2))) = (8*∫ h, w h)/(1+(m:ℝ)^2) := by rw [integral_mul_const]; ring
    rw [←h]
    apply integral_mono (length_integrable hw hs m) (hw.mul_const _)
    intro h
    by_cases hI : h∈Icc (1:ℝ) 2
    · apply mul_le_mul_of_nonneg_left _ (hw0 _)
      exact wilson_segment_window (by rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hI.1)]; exact hI.2 : |h|≤2) m
    · simp [hs h hI]

/-- The contraction after the charged trace, ∑ dⱼ(p) J(pⱼ), is finite
exactly when the original four-axis weighted sum is finite. A zero
photon mode can be removed by taking its weight to be zero. -/
theorem wilson_length_sewing_iff {w : ℝ → ℝ} (hw : Integrable w) (hw0 : ∀ h, 0≤w h)
    (hs : ∀ h, h ∉ Icc (1:ℝ) 2 → w h=0) (hM : 0<∫ h, w h)
    (d : Fin 4 → (Fin 4 → ℤ) → ℝ≥0∞) :
    (∑' t : Fin 4 × (Fin 4 → ℤ), d t.1 t.2 * ENNReal.ofReal (wilsonLengthResponse w (t.2 t.1))) < ∞ ↔
    (∑' t : Fin 4 × (Fin 4 → ℤ), d t.1 t.2 * ENNReal.ofReal (1/(1+(t.2 t.1:ℝ)^2))) < ∞ := by
  obtain ⟨c,hc,h⟩ := wilson_length_two_sided hw hw0 hs hM
  let B := fun t : Fin 4 × (Fin 4 → ℤ) => d t.1 t.2 * ENNReal.ofReal (1/(1+(t.2 t.1:ℝ)^2))
  let R := fun t : Fin 4 × (Fin 4 → ℤ) => d t.1 t.2 * ENNReal.ofReal (wilsonLengthResponse w (t.2 t.1))
  have hf (a : ℝ) (ha : 0≤a) (t : Fin 4 × (Fin 4 → ℤ)) :
      ENNReal.ofReal a * B t = d t.1 t.2 * ENNReal.ofReal (a/(1+(t.2 t.1:ℝ)^2)) := by
    dsimp only [B]
    rw [mul_left_comm,←ENNReal.ofReal_mul ha,mul_one_div]
  have lo : ENNReal.ofReal c * ∑' t, B t ≤ ∑' t, R t := by
    rw [←ENNReal.tsum_mul_left]; apply ENNReal.tsum_le_tsum
    intro t; rw [hf _ hc.le]; exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (h _).1) _
  have hi : (∑' t, R t) ≤ ENNReal.ofReal (8*∫ h, w h) * ∑' t, B t := by
    rw [←ENNReal.tsum_mul_left]; apply ENNReal.tsum_le_tsum
    intro t; rw [hf _ (by positivity)]; exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (h _).2) _
  constructor
  · intro hR
    rcases ENNReal.mul_lt_top_iff.mp (lo.trans_lt hR) with h'|h'|h'
    · exact h'.2
    · exact ((ENNReal.ofReal_pos.mpr hc).ne' h').elim
    · change (∑' t, B t) < ∞; rw [h']; exact ENNReal.zero_lt_top
  · exact fun hB => hi.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB)

end UV
