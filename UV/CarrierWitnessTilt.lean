import UV.CarrierCameron
import UV.CarrierWitnessTruncation

/-! A one-coordinate bounded witness from four translated partition functions.
Orthogonality of the two local probes makes the exponential normalization
identical in all four terms. The clipping step retains the strict sign. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Matrix
open scoped Topology ENNReal NNReal InnerProductSpace
namespace UV.CarrierTilt


variable {μ : Measure Ω} (hμ : Free μ)
include hμ

theorem translated_field {ρ : Measure OSFourSpace} [IsFiniteMeasure ρ]
    {Y : Ω → OSFourSpace → ℝ} (mY : Measurable (Function.uncurry Y))
    {H : OSFourSpace → V} (hH : Continuous H)
    (hY : ∀ x, ∀ᵐ z ∂μ, Y z x = z (H x)) (q : V) :
    ∀ᵐ z ∂μ, ∀ᵐ x ∂ρ, Y (translate q z) x = Y z x + ⟪q,H x⟫_ℝ := by
  haveI := free_probability hμ
  have hL := translate_law hμ (-q)
  rw [neg_neg] at hL
  apply (Measure.ae_ae_comm (p:=fun z x => Y (translate q z) x = Y z x + ⟪q,H x⟫_ℝ)
    (measurableSet_eq_fun (mY.comp (((translate_measurable q).comp measurable_fst).prodMk
      measurable_snd)) (mY.add (((continuous_const (y:=q)).inner (𝕜:=ℝ) hH).measurable.comp
        measurable_snd)))).mpr
  filter_upwards with x
  have ha : ∀ᵐ z ∂(tilted μ (-q)), Y (translate q z) x = translate q z (H x) := by
    apply ae_of_ae_map (f:=translate q) (translate_measurable q).aemeasurable
      (p:=fun z => Y z x = z (H x))
    rw [hL]
    exact hY x
  rw [tilted,ae_withDensity_iff (wx_measurable _).ennreal_ofReal] at ha
  filter_upwards [ha,hY x] with z hz hx
  rw [hz (ENNReal.ofReal_pos.mpr (exp_pos _)).ne',hx]
  rfl

theorem tilt_integrable (h : V) (K : Ω → ℝ) (mK : Measurable K) (hb : ∀ z, |K z| ≤ 1) :
    Integrable (fun z => wx h z * K z) μ := by
  have hi : Integrable (wx h) μ := by
    unfold wx
    simp_rw [exp_sub]
    exact (exp_integrable hμ h).div_const _
  refine hi.mono (((wx_measurable h).mul mK).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hb z)

omit hμ in
def balanced (c : ℝ) (x : ℝ) := exp (x-c)-exp (-x-c)

theorem balanced_product (p q : V) (hpq : ⟪p,q⟫_ℝ = 0) :
    let c := (‖p‖^2+‖q‖^2)/4
    ∀ᵐ z ∂μ, balanced c (z p) * balanced c (z q) =
        wx (p+q) z + wx (-(p+q)) z - wx (p-q) z - wx (-(p-q)) z := by
  intro c
  filter_upwards [linear_two hμ 1 1 p q,linear_two hμ (-1) (-1) p q,
    linear_two hμ 1 (-1) p q,linear_two hμ (-1) 1 p q] with z h₁ h₂ h₃ h₄
  simp only [one_smul,one_mul,neg_one_smul,neg_one_mul,←sub_eq_add_neg] at h₁ h₂ h₃ h₄
  have hr : z (-(p-q)) = -z p + z q := by
    rw [neg_sub,←neg_add_eq_sub]
    exact h₄
  unfold wx balanced
  rw [norm_neg,norm_neg,norm_add_sq_real,norm_sub_sq_real,hpq,h₁,show -(p+q) = -p-q by abel,h₂,h₃,hr]
  rw [sub_mul,mul_sub,mul_sub,←exp_add,←exp_add,←exp_add,←exp_add]
  unfold c
  ring_nf

theorem translated_partition_identity (p q : V) (hpq : ⟪p,q⟫_ℝ = 0)
    (K : Ω → ℝ) (mK : Measurable K) (hb : ∀ z, |K z| ≤ 1) :
    let c := (‖p‖^2+‖q‖^2)/4
    let Z := fun h => ∫ z, K (translate h z) ∂μ
    (∫ z, balanced c (z p) * balanced c (z q) * K z ∂μ) =
      Z (p+q) + Z (-(p+q)) - Z (p-q) - Z (-(p-q)) := by
  intro c Z
  let f := fun h z => wx h z * K z
  have hi (h) : Integrable (f h) μ := tilt_integrable hμ h K mK hb
  have he (h) : Z h = ∫ z, f h z ∂μ := (cameron hμ h K mK).symm
  rw [he,he,he,he,←integral_add (hi _) (hi _)]
  erw [←integral_sub ((hi _).add (hi _)) (hi _),
    ←integral_sub (((hi _).add (hi _)).sub (hi _)) (hi _)]
  apply integral_congr_ae
  filter_upwards [balanced_product hμ p q hpq] with z hz
  change balanced c (z p) * balanced c (z q) = _ at hz
  rw [hz]
  simp only [f,Pi.add_apply,Pi.sub_apply]
  ring

theorem bounded_negative_test (p q : V) (hpq : ⟪p,q⟫_ℝ = 0)
    (K : Ω → ℝ) (mK : Measurable K) (hb : ∀ z, |K z| ≤ 1)
    (hneg : let Z := fun h => ∫ z, K (translate h z) ∂μ
            Z (p+q) + Z (-(p+q)) - Z (p-q) - Z (-(p-q)) < 0) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∃ C : ℝ, ∀ x, |g x| ≤ C) ∧
      (∫ z, g (z p)*g (z q)*K z ∂μ) < 0 := by
  haveI := free_probability hμ
  apply bounded_truncation μ _ _ K (balanced ((‖p‖^2+‖q‖^2)/4))
    (measurable_pi_apply p) (measurable_pi_apply q) mK (by unfold balanced;fun_prop)
  exact (translated_partition_identity hμ p q hpq K mK hb).trans_lt hneg

end UV.CarrierTilt
