import UV.DetectedMarkCost
import UV.GaussianZeroEvaluation

/-! The unmarked four-dimensional cost has coefficient π² in front of the
logarithm. A single explicit constant bounds the error for all depths in (0,1]. -/

noncomputable section
open MeasureTheory Set Filter Real Asymptotics
open scoped Topology

namespace UV.DetectedMark

private def rationalModel (τ u : ℝ) := u * exp (-τ * u ^ 2) / (1 + u ^ 2)

private theorem model_integral {τ : ℝ} (hτ : 0 < τ) :
    2 * (∫ u : ℝ in Ioi 0, rationalModel τ u) = exp τ * exponentialIntegral τ := by
  have h := integral_comp_rpow_Ioi_of_pos (g := fun w : ℝ => exp (-τ * w) / (w + 1))
    (by norm_num : (0 : ℝ) < 2)
  norm_num only [Real.rpow_two, Real.rpow_one, smul_eq_mul] at h
  have he (x : ℝ) : 2 * x * (exp (-τ * x ^ 2) / (x ^ 2 + 1)) = 2 * rationalModel τ x := by
    unfold rationalModel
    rw [add_comm (x ^ 2)]
    ring
  simp_rw [he] at h
  rw [integral_const_mul, exponential_shifted_first_integral hτ zero_lt_one, mul_one] at h
  exact h

private theorem model_integrable {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (rationalModel τ) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq hτ (s := 1) (by norm_num)
  apply h.mono'
  · exact (by unfold rationalModel; fun_prop : Measurable (rationalModel τ)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    simp only [rationalModel, Real.rpow_one, Real.norm_of_nonneg (by positivity :
      0 ≤ u * exp (-τ * u ^ 2) / (1 + u ^ 2))]
    exact div_le_self (by positivity) (by nlinarith [sq_nonneg u])

/-- Rationalizing the difference leaves a uniformly integrable error on the ray. -/
private theorem unmarked_comparison {τ : ℝ} (hτ : 0 < τ) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ π / 2 ∧
      cost 0 τ = π ^ 2 * (exp τ * exponentialIntegral τ + 2 * e) := by
  let d := fun u : ℝ => exp (-τ * u ^ 2) / ((1 + u ^ 2) * (√(1 + u ^ 2) + u))
  have hd (u : ℝ) (hu : 0 < u) : 0 ≤ d u ∧ d u ≤ (1 + u ^ 2)⁻¹ := by
    have hs : 1 ≤ √(1 + u ^ 2) := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg u])
    have hp : 0 < 1 + u ^ 2 := by positivity
    have he : exp (-τ * u ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
    dsimp [d]
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity), ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
    linarith
  have hi : IntegrableOn d (Ioi 0) := by
    apply integrable_inv_one_add_sq.integrableOn.mono'
    · exact (by dsimp [d]; fun_prop : Measurable d).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_of_nonneg (hd u hu).1]
      exact (hd u hu).2
  refine ⟨∫ u in Ioi 0, d u, setIntegral_nonneg measurableSet_Ioi (fun u hu => (hd u hu).1), ?_, ?_⟩
  · have h := integral_mono_ae hi integrable_inv_one_add_sq.integrableOn
      ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono (fun u hu => (hd u hu).2))
    simpa using h
  · have he : (∫ u : ℝ in Ioi 0, exp (-τ * u ^ 2) / √(1 + u ^ 2)) =
        (∫ u : ℝ in Ioi 0, rationalModel τ u) + ∫ u : ℝ in Ioi 0, d u := by
      rw [← integral_add (model_integrable hτ) hi]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hu' : 0 < u := hu
      have hr : 0 < √(1 + u ^ 2) := by positivity
      have hs := Real.sq_sqrt (by positivity : 0 ≤ 1 + u ^ 2)
      dsimp [rationalModel, d]
      field_simp
      linear_combination -u * hs
    rw [cost_eq_ray 0 hτ]
    simp only [pow_zero, one_mul, he, ← model_integral hτ]
    ring

private theorem scaled_E1_error {τ : ℝ} (hτ : 0 < τ) :
    0 ≤ (exp τ - 1) * exponentialIntegral τ ∧
      (exp τ - 1) * exponentialIntegral τ ≤ 1 := by
  have hpos : 0 ≤ exponentialIntegral τ :=
    setIntegral_nonneg measurableSet_Ioi (fun w hw => by
      have := hτ.trans hw; positivity)
  have he : 0 ≤ exp τ - 1 := sub_nonneg.mpr (Real.one_le_exp hτ.le)
  refine ⟨mul_nonneg he hpos, ?_⟩
  have hbound : exponentialIntegral τ ≤ exp (-τ) / τ := by
    have h := integral_mono_ae (exponentialIntegral_integrable hτ)
      ((integrableOn_exp_neg_Ioi τ).div_const τ)
      ((ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := τ))).mono
        fun w hw => div_le_div_of_nonneg_left (exp_nonneg (-w)) hτ hw.le)
    simpa only [exponentialIntegral, integral_div, integral_exp_neg_Ioi] using h
  calc
    _ ≤ (exp τ - 1) * (exp (-τ) / τ) := mul_le_mul_of_nonneg_left hbound he
    _ = (1 - exp (-τ)) / τ := by rw [Real.exp_neg]; field_simp
    _ ≤ 1 := by rw [div_le_one hτ]; linarith [Real.add_one_le_exp (-τ)]

/-- A uniform bound for the O(1) in eq:uvpeN-mark-threshold, with the original
π² Fourier-free Lebesgue normalization of the marked integral. -/
theorem zero_order_error_bound {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    |cost 0 τ - π ^ 2 * log (1 / τ)| ≤ π ^ 2 * (π + 2 + |eulerMascheroniConstant|) := by
  obtain ⟨e, he0, heπ, he⟩ := unmarked_comparison hτ
  have hsmall := abs_le.mp (exponentialIntegral_error_bound hτ)
  obtain ⟨hlo, hhi⟩ := scaled_E1_error hτ
  rw [he, one_div, Real.log_inv, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg π)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg π)
  apply abs_le.mpr
  constructor <;> nlinarith [abs_nonneg eulerMascheroniConstant,
    le_abs_self eulerMascheroniConstant, neg_le_abs eulerMascheroniConstant, Real.pi_pos]

/-- The zero-m clause of eq:uvpeN-mark-threshold for positive depths tending to zero. -/
theorem zero_order_logarithmic :
    (fun τ : ℝ => cost 0 τ - π ^ 2 * log (1 / τ)) =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) := by
  apply isBigO_iff.mpr
  refine ⟨π ^ 2 * (π + 2 + |eulerMascheroniConstant|), ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with τ hτ hτ1
  simpa only [Real.norm_eq_abs, abs_one, mul_one] using zero_order_error_bound hτ hτ1.le

end UV.DetectedMark
