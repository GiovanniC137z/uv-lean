import UV.ZeroLaplaceMass

/-! Sharp sign comparison for the two distinct radial coefficients.
The common exponential multiplier is evaluated at the sign change. -/

noncomputable section
open Filter MeasureTheory Real Set UV.SectorPlane
namespace UV.OutsideNormalization

theorem crossing {t : ℝ} (ht : 0 < t) :
    (t ≤ 7 → 0 ≤ a t - translated b t) ∧ (7 ≤ t → a t - translated b t ≤ 0) := by
  by_cases h : 1 < t
  · rw [tail_difference t h]
    have ha : 0 ≤ 24 * (t-1) := mul_nonneg (by norm_num) (sub_nonneg.mpr h.le)
    constructor
    · intro h7
      exact div_nonneg (mul_nonneg ha (sub_nonneg.mpr h7)) (by positivity)
    · intro h7
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr h7)) (by positivity)
  · rw [translated, indicator_of_notMem (show t + -1 ∉ Ioi (0:ℝ) by rw [mem_Ioi]; linarith),
      sub_zero]
    exact ⟨fun _ => by unfold a; positivity,fun _ => by exfalso; linarith⟩

theorem tilted_density {x : ℝ} (hx : 0 < x) :
    let f := fun t => exp (-(x*t)) * (a t - translated b t)
    Integrable f positive ∧ (∫ t, f t ∂positive) = chordB x - exp (-x)*chordA x := by
  let g := fun s => exp (-(x*s))*b s
  have he (t : ℝ) : exp (-(x*t)) * translated b t = exp (-x)*translated g t := by
    by_cases ht : t + -1 ∈ Ioi (0:ℝ)
    · rw [translated,translated,indicator_of_mem ht,indicator_of_mem ht]
      dsimp [g]
      rw [← mul_assoc,← exp_add]
      congr 2
      ring
    · simp [translated,ht]
  obtain ⟨hi,hh⟩ := shift (show Integrable g positive from (b_formula hx).2.1)
  have h : (fun t => exp (-(x*t)) * (a t - translated b t)) =
      (fun t => exp (-(x*t)) * a t) - (fun t => exp (-x) * translated g t) := by
    funext t
    rw [Pi.sub_apply,mul_sub,he]
  dsimp only
  rw [h]
  refine ⟨(a_formula hx).2.1.sub (hi.const_mul _),?_⟩
  rw [integral_sub' (a_formula hx).2.1 (hi.const_mul _),integral_const_mul,hh,
    laplace_chordA hx,laplace_chordB hx]

theorem radial_gap {x : ℝ} (hx : 0 < x) :
    3 * exp (-(7*x)) ≤ chordB x - exp (-x)*chordA x := by
  obtain ⟨hi,he⟩ := tilted_density hx
  rw [← he,mul_comm,← signed_mass.2,← integral_const_mul]
  refine integral_mono_ae (signed_mass.1.const_mul _) hi ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  obtain ⟨hs,hl⟩ := crossing (show 0 < t from ht)
  rcases le_total t 7 with h|h
  · exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) (hs h)
  · exact mul_le_mul_of_nonpos_right (exp_le_exp.mpr (by nlinarith)) (hl h)

end UV.OutsideNormalization