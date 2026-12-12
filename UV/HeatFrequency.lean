import UV.HeatPolarizationBound

noncomputable section
namespace UV.MeasuredFinish
open MeasureTheory Set Real Filter
open scoped ENNReal

def gaussianMoment := ∫ w : ℝ, w^2 * exp (-(w^2))

theorem frequency_gaussian {r : ℝ} (hr : 0<r) :
    (∫⁻ w : ℝ, ENNReal.ofReal (w^2 * exp (-(r*w^2)))) =
      ENNReal.ofReal ((√r)^(-3:ℤ) * gaussianMoment) := by
  have hi : Integrable (fun w : ℝ => w^2*exp (-(r*w^2))) := by
    simpa only [Real.rpow_two,neg_mul] using
      integrable_rpow_mul_exp_neg_mul_sq hr (by norm_num : (-1:ℝ)<2)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun w => by positivity)]
  have h := Measure.integral_comp_mul_left (fun w : ℝ => w^2 * exp (-(w^2))) (√r)
  simp only [mul_pow,sq_sqrt hr.le,abs_of_pos (inv_pos.mpr (sqrt_pos.mpr hr)),
    smul_eq_mul,mul_assoc,integral_const_mul] at h
  congr 1
  rw [show (√r)^(-3:ℤ) = (√r)⁻¹/r by
    rw [zpow_neg,zpow_ofNat,show (√r)^3 = √r*r by rw [pow_succ,sq_sqrt hr.le,mul_comm]]
    field_simp]
  unfold gaussianMoment
  rw [div_mul_eq_mul_div,eq_div_iff hr.ne',mul_comm _ r]
  exact h

theorem frequency_slice (m k : ℝ) {t b : ℝ} (ht : 0<t) (hb : 0<b) :
    (∫⁻ w : ℝ, ENNReal.ofReal (w^2) * ENNReal.ofReal b *
      ENNReal.ofReal (exp (-(t*(m^2+b*(w^2+k^2))))/t)) ≤
    ENNReal.ofReal gaussianMoment * ENNReal.ofReal (b^(-(1/2):ℝ)) *
      ENNReal.ofReal (exp (-(m^2*t))/t^(5/2:ℝ)) := by
  let C := b*exp (-(m^2*t))/t
  have hc : 0 ≤ C := by unfold C; positivity
  have hg : 0 ≤ gaussianMoment := integral_nonneg fun _ => by positivity
  have hr := mul_pos ht hb
  calc
    _ ≤ ∫⁻ w : ℝ, ENNReal.ofReal C * ENNReal.ofReal (w^2*exp (-(t*b*w^2))) := by
      apply lintegral_mono
      intro w
      simp only [←ENNReal.ofReal_mul (sq_nonneg w),← ENNReal.ofReal_mul hc,
        ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg w) hb.le)]
      apply ENNReal.ofReal_le_ofReal
      have he : exp (-(t*(m^2+b*(w^2+k^2)))) ≤ exp (-(m^2*t))*exp (-(t*b*w^2)) := by
        rw [←exp_add,exp_le_exp]
        nlinarith [mul_nonneg hr.le (sq_nonneg k)]
      unfold C
      refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he ht.le)
        (mul_nonneg (sq_nonneg w) hb.le)) ?_
      exact le_of_eq (by ring)
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,frequency_gaussian hr,
        ← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul hg,
        ← ENNReal.ofReal_mul (mul_nonneg hg (by positivity))]
      congr 1
      rw [zpow_neg,zpow_ofNat,sqrt_mul ht.le,Real.rpow_neg hb.le,←Real.sqrt_eq_rpow,
        show (5:ℝ)/2 = 2+1/2 by norm_num,rpow_add ht,rpow_two,←Real.sqrt_eq_rpow]
      unfold C
      have ht2 := sq_sqrt ht.le
      have hb2 := sq_sqrt hb.le
      field_simp
      ring_nf
      simp [ht2,hb2]
      ring

/-- Tonelli applies even before imposing finiteness of the unmarked vacuum. -/
theorem frequency_budget {W : ℝ → ℝ≥0∞} (hw : Measurable W) (e m k : ℝ) :
    (∫⁻ w : ℝ, ENNReal.ofReal (w^2) * (ENNReal.ofReal (k^2) * heatPhoton W e m (w^2+k^2))) ≤
      ENNReal.ofReal (k^2) * ENNReal.ofReal (e^2/(2*π^2)) * ENNReal.ofReal gaussianMoment *
      (∫⁻ x in Ioo (0:ℝ) 1, ENNReal.ofReal (betaParameter x^(-(1/2):ℝ))) *
      ∫⁻ t in Ioi (0:ℝ), W t * ENNReal.ofReal (exp (-(m^2*t))/t^(5/2:ℝ)) := by
  let c := ENNReal.ofReal (k^2) * ENNReal.ofReal (e^2/(2*π^2))
  let f := fun (w x t : ℝ) => ENNReal.ofReal (w^2) * ENNReal.ofReal (betaParameter x) *
    ENNReal.ofReal (exp (-(t*(m^2+betaParameter x*(w^2+k^2))))/t)
  let H := fun (w x : ℝ) => ∫⁻ t in Ioi (0:ℝ), W t * f w x t
  have hm : Measurable (Function.uncurry H) := by
    unfold H Function.uncurry
    apply Measurable.lintegral_prod_right (f:=fun z : ℝ×ℝ => fun t => W t * f z.1 z.2 t)
    unfold Function.uncurry f betaParameter; fun_prop
  have expand (w : ℝ) :
      ENNReal.ofReal (w^2) * (ENNReal.ofReal (k^2) * heatPhoton W e m (w^2+k^2)) =
        c * ∫⁻ x in Ioo (0:ℝ) 1, H w x := by
    rw [hard_profile_integral hw,← restrict_Ioo_eq_restrict_Ioc]
    unfold c H f
    rw [show ∀ a b d z : ℝ≥0∞, a * (b * (d*z)) = b*d*(a*z) by intros; ac_rfl,
      ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    apply lintegral_congr
    intro x
    dsimp
    rw [←mul_assoc,←lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    apply lintegral_congr
    intro t
    dsimp
    ac_rfl
  simp_rw [expand]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    lintegral_lintegral_swap hm.aemeasurable]
  rw [mul_assoc c, mul_assoc c,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ←lintegral_mul_const _ (by unfold betaParameter; fun_prop)]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le c)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hb : 0 < betaParameter x := mul_pos hx.1 (sub_pos.mpr hx.2)
  unfold H
  have hf : Measurable (Function.uncurry (fun w t => W t * f w x t)) := by
    unfold Function.uncurry f; fun_prop
  rw [lintegral_lintegral_swap hf.aemeasurable,
    ←lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [lintegral_const_mul _ (by unfold f; fun_prop),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (frequency_slice m k ht hb) (zero_le _)

theorem frequency_finite {W : ℝ → ℝ≥0∞} (hw : Measurable W) (hW : ∀ t, 0<t → W t ≤ 1)
    {m : ℝ} (hm : m ≠ 0) (e k : ℝ)
    (hv : (∫⁻ t in Ioi (0:ℝ), unmarked W m t) < ⊤) :
    (∫⁻ w : ℝ, ENNReal.ofReal (w^2) * (ENNReal.ofReal (k^2) * heatPhoton W e m (w^2+k^2))) < ⊤ := by
  have he : (∫⁻ x in Ioo (0:ℝ) 1, ENNReal.ofReal (betaParameter x^(-(1/2):ℝ))) < ⊤ := by
    have hn : 0 ≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] (fun x => betaParameter x^(-(3/4):ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact Real.rpow_nonneg (beta_bounds ⟨hx.1,hx.2.le⟩).1 _
    refine lt_of_le_of_lt ?_ ((ofReal_integral_eq_lintegral_ofReal endpoint_weight hn) ▸
      ENNReal.ofReal_lt_top (r:=∫ x in Ioo (0:ℝ) 1, betaParameter x^(-(3/4):ℝ)))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge
      (mul_pos hx.1 (sub_pos.mpr hx.2)) (beta_bounds ⟨hx.1,hx.2.le⟩).2 (by norm_num))
  refine lt_of_le_of_lt (frequency_budget hw e m k) (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top) he) ?_)
  have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_ne_zero hm)) 0
  have ht : (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (exp (-(m^2)*t))) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr ⟨hv,ht⟩)
  rw [←lintegral_add_left (by unfold unmarked; fun_prop)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
  change 0<t at h
  by_cases hu : t ≤ 1
  · apply le_add_right
    unfold unmarked
    apply mul_le_mul_of_nonneg_left _ (zero_le _)
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
    rw [←Real.rpow_natCast t 3]
    exact Real.rpow_le_rpow_of_exponent_ge h hu (by norm_num)
  · apply le_add_left
    rw [neg_mul]
    apply (mul_le_of_le_one_left (zero_le _) (hW t h)).trans
    exact ENNReal.ofReal_le_ofReal (div_le_self (exp_pos _).le (one_le_rpow (le_of_not_ge hu) (by norm_num)))

end UV.MeasuredFinish
