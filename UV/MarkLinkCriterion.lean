import UV.MarkHighRatio
import UV.CompletionNonnegativeFatou

/-! A necessary and sufficient moment condition for all mixtures, including laws with an infinite threshold moment. -/
noncomputable section
namespace UV.MarkThreshold
open MeasureTheory Real Set Filter UV.MeasuredFinish UV.DiracTransfer
open scoped Topology ENNReal
variable {t : ℝ}


variable {s : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
def form (μ : Measure ℝ) (u : ℝ) := ∫ b,b/(b-u) ∂μ
def ratio (s t b : ℝ) := b/(s*t-b)

theorem abs_form (hs : 0<s) (hμ : ∀ᵐ b ∂μ,b∈Ioo 0 s) (ht : 1<t) :
    Integrable (ratio s t) μ ∧ 0 ≤ᵐ[μ] ratio s t ∧
    |form μ (s*t)|=∫ b,ratio s t b ∂μ := by
  have hp : s<s*t := (lt_mul_iff_one_lt_right hs).mpr ht
  have hn : 0 ≤ᵐ[μ] ratio s t := by
    filter_upwards [hμ] with b hb
    exact div_nonneg hb.1.le (sub_nonneg.mpr (hb.2.trans hp).le)
  have hi : Integrable (ratio s t) μ := by
    refine (integrable_const (s/(s*t-s))).mono'
      (by apply Measurable.aestronglyMeasurable;unfold ratio;fun_prop) ?_
    filter_upwards [hμ,hn] with b hb hh
    rw [norm_of_nonneg hh]
    exact div_le_div₀ hs.le hb.2.le (sub_pos.mpr hp) (sub_le_sub_left hb.2.le _)
  refine ⟨hi,hn,?_⟩
  have he : form μ (s*t) = -(∫ b,ratio s t b ∂μ) := by
    unfold form
    rw [←integral_neg]
    apply integral_congr_ae
    filter_upwards with b
    rw [ratio,←div_neg_eq_neg_div,neg_sub]
  rw [he,abs_neg,abs_of_nonneg (integral_nonneg_of_ae hn)]

theorem criterion (hs : 0<s) (hμ : ∀ᵐ b ∂μ,b∈Ioo 0 s) :
    (∀ t : ℝ,1<t → |form μ (s*t)|^2 ≤ R t) ↔
      Integrable (fun b => b/(s-b)) μ ∧ (∫ b,b/(s-b) ∂μ) ≤ 1 := by
  constructor
  · intro h
    let u := fun n : ℕ => (1:ℝ)+((n:ℝ)+1)⁻¹
    have hn (n : ℕ) : 1<u n := lt_add_of_pos_right _ (by positivity)
    have hu : Tendsto u atTop (𝓝 1) := by
      simpa [u] using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_add (1:ℝ)
    apply NonnegativeFatou.integrable_limit_of_bounded_integrals zero_le_one
      (u:=fun n => ratio s (u n)) (fun n => (abs_form hs hμ (hn n)).1)
      (fun n => (abs_form hs hμ (hn n)).2.1)
    · intro n
      rw [←(abs_form hs hμ (hn n)).2.2]
      nlinarith [(h _ (hn n)).trans (ratio_le (hn n))]
    · apply Measurable.aestronglyMeasurable;fun_prop
    · filter_upwards [hμ] with b hb
      exact div_nonneg hb.1.le (sub_nonneg.mpr hb.2.le)
    · filter_upwards [hμ] with b hb
      simpa only [mul_one,ratio] using (tendsto_const_nhds (x:=b)).div
        ((hu.const_mul s).sub_const b) (by rw [mul_one];exact (sub_pos.mpr hb.2).ne')
  · rintro ⟨hi,hm⟩ t ht
    have ht' : 0<t := by linarith
    have hl : |form μ (s*t)| ≤ 1/t := by
      obtain ⟨ha,_,he⟩ := abs_form hs hμ ht
      rw [he]
      refine (integral_mono_ae ha (hi.div_const t) ?_).trans ?_
      · filter_upwards [hμ] with b hb
        simp only [ratio]
        have hb' := sub_pos.mpr hb.2
        have hb'' := sub_pos.mpr (hb.2.trans ((lt_mul_iff_one_lt_right hs).mpr ht))
        field_simp
        nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr ht.le)]
      · rw [integral_div]
        exact div_le_div_of_nonneg_right hm ht'.le
    apply le_trans (pow_le_pow_left₀ (abs_nonneg _) hl 2)
    rw [div_pow,one_pow]
    exact ratio_floor ht

end UV.MarkThreshold
