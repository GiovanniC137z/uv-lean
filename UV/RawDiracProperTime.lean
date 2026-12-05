import UV.RootMagneticResponse

/-! The finite-window quadratic response of one charged spinor and its
uniform logarithmic ultraviolet asymptotic. -/
noncomputable section
namespace UV.RawDirac
open Filter MeasureTheory Real Set
open scoped Topology Interval

/-- Zero-field-subtracted spinor heat bracket, with its removable value at zero. -/
def bracket (x : ℝ) : ℝ := if x = 0 then 0 else x * cosh x / sinh x - 1

theorem bracket_quadratic :
    Tendsto (fun x => bracket x / x^2) (𝓝[≠] (0 : ℝ)) (𝓝 (1/3)) := by
  have hs : Tendsto (fun x : ℝ => x⁻¹ * sinh x) (𝓝[≠] 0) (𝓝 1) := by
    simpa [smul_eq_mul] using (Real.hasDerivAt_sinh 0).tendsto_slope_zero
  have hn : ∀ᶠ x : ℝ in 𝓝[≠] 0, x ≠ 0 := self_mem_nhdsWithin
  have hd (x : ℝ) : HasDerivAt (fun y => y * cosh y - sinh y) (x*sinh x) x := by
    convert ((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x) using 1
    dsimp
    ring
  have hr : Tendsto (fun x : ℝ => x*sinh x/(3*x^2)) (𝓝[≠] 0) (𝓝 (1/3)) := by
    refine (hs.div_const 3).congr' (hn.mono fun x hx => ?_)
    dsimp; field_simp [hx]
  have hnum : Tendsto (fun x : ℝ => x * cosh x - sinh x) (𝓝[≠] 0) (𝓝 0) := by
    have h : Continuous (fun x : ℝ => x*cosh x-sinh x) := by fun_prop
    simpa using (h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun x : ℝ => (x*cosh x-sinh x)/x^3) (𝓝[≠] 0) (𝓝 (1/3)) := by
    have hpow (x : ℝ) : HasDerivAt (fun y : ℝ => y^3) (3*x^2) x := by simpa using hasDerivAt_pow 3 x
    have hpow0 : Tendsto (fun y : ℝ => y^3) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_pow 3).continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall hd) (Eventually.of_forall hpow)
      (hn.mono fun x hx => mul_ne_zero (by norm_num) (pow_ne_zero _ hx)) hnum hpow0 hr
  have h := hc.div hs (by norm_num)
  rw [div_one] at h
  refine h.congr' (hn.mono fun x hx => ?_)
  dsimp; rw [bracket, if_neg hx]
  field_simp [hx, sinh_ne_zero.mpr hx]

/-- The positive one-half determinant proper-time convention. Here b=eB. -/
def action (m δ T b : ℝ) : ℝ :=
  (2/(4*π)^2) * ∫ t in Ioc δ T, exp (-t*m^2) / t^3 * bracket (b*t)

/-- Insert a proper-time observable, for example the return of the normal
heat flow, before integrating the spin trace. -/
def weightedAction (w : ℝ → ℝ) (m δ T b : ℝ) : ℝ :=
  (2/(4*π)^2) * ∫ t in Ioc δ T, w t * (exp (-t*m^2) / t^3) * bracket (b*t)

/-- Pull the quadratic coefficient of a heat bracket through a finite
positive proper-time window with an integrable observable. The bracket may
have a separately assigned value at zero. -/
theorem weighted_quadratic_integral {F : ℝ → ℝ} (hF : Measurable F) {L : ℝ}
    (hL : Tendsto (fun x => F x / x^2) (𝓝[≠] (0:ℝ)) (𝓝 L)) {δ T : ℝ} (hδ : 0 < δ)
    {W : ℝ → ℝ} (hW : IntegrableOn W (Ioc δ T)) :
    Tendsto (fun b => (∫ t in Ioc δ T, W t * (F (b*t)/t^2))/b^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (L * ∫ t in Ioc δ T, W t)) := by
  let K := (volume : Measure ℝ).restrict (Ioc δ T)
  obtain ⟨d,hd,hnear⟩ := Metric.tendsto_nhdsWithin_nhds.mp hL 1 one_pos
  have hmax : 0 < max T 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsmall₀ : ∀ᶠ b : ℝ in 𝓝 (0:ℝ), |b| < d/max T 1 :=
    continuous_abs.continuousAt (Iio_mem_nhds (by simpa only [abs_zero] using div_pos hd hmax))
  have hsmall := hsmall₀.filter_mono (nhdsWithin_le_nhds (s:=({0}ᶜ : Set ℝ)))
  have hn : ∀ᶠ b : ℝ in 𝓝[≠] 0, b ≠ 0 := self_mem_nhdsWithin
  have H := tendsto_integral_filter_of_dominated_convergence (μ:=K) (l:=𝓝[≠] (0:ℝ))
    (F:=fun b t => W t * (F (b*t) / (b*t)^2)) (f:=fun t => W t * L)
    (fun t => ‖W t‖*(|L|+1)) ?_ ?_ (hW.norm.mul_const _) ?_
  · rw [integral_mul_const, mul_comm _ L] at H
    apply H.congr'
    filter_upwards [hn] with b hb
    rw [← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t _
    dsimp only
    rw [mul_pow]
    ring
  · exact Eventually.of_forall fun b => hW.aestronglyMeasurable.mul ((hF.comp (measurable_const_mul b)).div
      ((measurable_const_mul b).pow_const 2)).aestronglyMeasurable
  · filter_upwards [hn,hsmall] with b hb hbs
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc δ T) measurableSet_Ioc] with t ht
    have ht0 := hδ.trans ht.1
    have hbt : |b*t| < d := by
      rw [abs_mul, abs_of_pos ht0]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ht.2.trans (le_max_left _ _)) (abs_nonneg _))
        ((lt_div_iff₀ hmax).mp hbs)
    have hz : b*t ∈ ({0}ᶜ : Set ℝ) := mul_ne_zero hb ht0.ne'
    have h := hnear hz (by simpa [Real.dist_eq] using hbt)
    rw [Real.dist_eq] at h
    have hl := abs_lt.mp h
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [neg_abs_le L], by linarith [le_abs_self L]⟩
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc δ T) measurableSet_Ioc] with t ht
    have ht0 := hδ.trans ht.1
    have hs : Tendsto (fun b : ℝ => b*t) (𝓝[≠] 0) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, hn.mono fun b hb => mul_ne_zero hb ht0.ne'⟩
      simpa using (continuous_id.mul continuous_const : Continuous (fun b : ℝ => b*t)).continuousAt
        (x:=0) |>.tendsto.mono_left nhdsWithin_le_nhds
    exact (hL.comp hs).const_mul (W t)

private theorem field_coefficient (w : ℝ → ℝ) (m : ℝ) {δ T : ℝ} (hδ : 0 < δ)
    (hw : IntegrableOn (fun t => w t * (exp (-t*m^2)/t)) (Ioc δ T)) :
    Tendsto (fun b => weightedAction w m δ T b / b^2) (𝓝[≠] (0:ℝ))
      (𝓝 (1/(24*π^2) * ∫ t in Ioc δ T, w t * (exp (-t*m^2)/t))) := by
  have hF : Measurable bracket := by
    unfold bracket
    exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
  have h := (weighted_quadratic_integral hF bracket_quadratic hδ hw).const_mul (2/(4*π)^2)
  rw [show 2/(4*π)^2 * ((1/3) * ∫ t in Ioc δ T, w t * (exp (-t*m^2)/t)) =
      1/(24*π^2) * (∫ t in Ioc δ T, w t * (exp (-t*m^2)/t)) by ring] at h
  apply h.congr
  intro b
  dsimp only
  rw [weightedAction, mul_div_assoc]
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  dsimp only
  ring

/-- Quadratic response with the same observable on the magnetic and zero-field blocks. -/
theorem weighted_raw_log (w : ℝ → ℝ) (e m : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hT : δ < T)
    (hw : IntegrableOn (fun t => w t * (exp (-t*m^2)/t)) (Ioc δ T)) :
    Tendsto (fun B => weightedAction w m δ T (e*B) / B^2) (𝓝[≠] (0:ℝ))
      (𝓝 (e^2/(24*π^2) * ∫ t in δ..T, w t * (exp (-t*m^2)/t))) := by
  rw [intervalIntegral.integral_of_le hT.le]
  by_cases he : e = 0
  · simp [he, weightedAction, bracket]
  have hsel : Tendsto (fun B : ℝ => e*B) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hn : ∀ᶠ B : ℝ in 𝓝[≠] 0, B ≠ 0 := self_mem_nhdsWithin
    refine ⟨?_, hn.mono fun B hB => mul_ne_zero he hB⟩
    simpa using (continuous_const.mul continuous_id : Continuous (fun B : ℝ => e*B)).continuousAt
      (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
  have h := ((field_coefficient w m hδ hw).comp hsel).const_mul (e^2)
  rw [show e^2/(24*π^2) * (∫ t in Ioc δ T, w t * (exp (-t*m^2)/t)) =
      e^2 * (1/(24*π^2) * (∫ t in Ioc δ T, w t * (exp (-t*m^2)/t))) by ring]
  apply h.congr
  intro B
  dsimp; rw [mul_pow]; field_simp [he]

/-- The actual B² coefficient at every fixed positive proper-time window. -/
theorem raw_log (e m : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hT : δ < T) :
    Tendsto (fun B => action m δ T (e*B) / B^2) (𝓝[≠] (0:ℝ))
      (𝓝 (e^2/(24*π^2) * ∫ t in δ..T, exp (-t*m^2)/t)) := by
  have hc : ContinuousOn (fun t : ℝ => exp (-t*m^2) / t) (Icc δ T) :=
    ContinuousOn.div (by fun_prop) continuousOn_id (fun t ht => (hδ.trans_le ht.1).ne')
  simpa only [weightedAction, action, one_mul] using weighted_raw_log (fun _ => 1) e m hδ hT
    (by simpa only [one_mul] using (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)

/-- Uniform remainder for the FμνFμν coefficient, half the B² coefficient. -/
theorem local_log_error (e m : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hT : δ ≤ T) :
    let C := e^2/(48*π^2)
    0 ≤ C * log (T/δ) - C * (∫ t in δ..T, exp (-t*m^2)/t) ∧
    C * log (T/δ) - C * (∫ t in δ..T, exp (-t*m^2)/t) ≤ C*(T-δ)*m^2 := by
  obtain ⟨hl, hu⟩ := UV.RootMagnetic.root_proper_time_log_bounds m hδ hT
  dsimp only
  rw [← mul_sub, mul_assoc]
  exact ⟨mul_nonneg (by positivity) hl, mul_le_mul_of_nonneg_left hu (by positivity)⟩

/-- At every nonzero charge, the unrenormalized local coefficient actually
tends to positive infinity as the common lower cutoff tends to zero. -/
theorem local_log_diverges {e : ℝ} (he : e ≠ 0) (m : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun δ : ℝ => e^2/(48*π^2) * (∫ t in δ..T, exp (-t*m^2)/t))
      (𝓝[>] 0) atTop := by
  apply Tendsto.const_mul_atTop (by positivity : 0 < e^2 / (48*π^2))
  apply tendsto_atTop.mpr
  intro Q
  have hlog := (tendsto_atBot.mp Real.tendsto_log_nhdsGT_zero) (log T - Q - T*m^2)
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < T :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  filter_upwards [hlog, hsmall, hpos] with δ hδlog hδT hδ
  have hu := (UV.RootMagnetic.root_proper_time_log_bounds m hδ hδT.le).2
  rw [log_div hT.ne' hδ.ne'] at hu
  nlinarith [mul_nonneg hδ.le (sq_nonneg m)]

end UV.RawDirac
