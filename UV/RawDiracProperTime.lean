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

private def readout := Function.update (fun x => bracket x / x^2) 0 (1/3 : ℝ)

private theorem readout_continuous : Continuous readout := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x; exact continuousAt_update_same.mpr bracket_quadratic
  · apply ContinuousAt.congr_of_eventuallyEq (f := fun y : ℝ => (y*cosh y / sinh y - 1)/y^2)
    · fun_prop (disch := first | assumption | exact sinh_ne_zero.mpr hx | positivity)
    · exact (eventually_ne_nhds hx).mono fun y hy => by
        simp [readout, bracket, hy]

/-- The positive one-half determinant proper-time convention. Here b=eB. -/
def action (m δ T b : ℝ) : ℝ :=
  (2/(4*π)^2) * ∫ t in Ioc δ T, exp (-t*m^2) / t^3 * bracket (b*t)

private theorem field_coefficient (m : ℝ) {δ T : ℝ} (hδ : 0 < δ) :
    Tendsto (fun b => action m δ T b / b^2) (𝓝[≠] (0:ℝ))
      (𝓝 (1/(24*π^2) * ∫ t in Ioc δ T, exp (-t*m^2)/t)) := by
  let W (t : ℝ) := (2/(4*π)^2) * exp (-t*m^2) / t
  let K := (volume : Measure ℝ).restrict (Ioc δ T)
  have hW : ContinuousOn W (Icc δ T) := by
    apply ContinuousOn.div (by fun_prop) continuousOn_id
    exact fun t ht => (hδ.trans_le ht.1).ne'
  have hi : Integrable W K := (hW.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn readout_continuous.continuousOn
  have H := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[≠] (0:ℝ)) (μ := K)
    (F := fun b t => W t * readout (b*t)) (f := fun t => W t * (1/3))
    (fun t => ‖W t‖*C) ?_ ?_ (hi.norm.mul_const C) ?_
  · have he : (∫ t, W t * (1/3) ∂K) = 1/(24*π^2) * ∫ t in Ioc δ T, exp (-t*m^2)/t := by
      rw [← integral_const_mul]; apply integral_congr_ae
      exact Eventually.of_forall fun t => by dsimp only [W]; ring
    rw [he] at H
    refine H.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hb' : b ≠ 0 := hb
    rw [action, ← integral_const_mul, ← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only [W]
    rw [readout, Function.update_of_ne (mul_ne_zero hb' (hδ.trans ht.1).ne')]
    ring
  · refine Eventually.of_forall fun b => hi.aestronglyMeasurable.mul ?_
    exact (readout_continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · have hn : ∀ᶠ b : ℝ in 𝓝 (0 : ℝ), |b| < 1 :=
      continuous_abs.continuousAt (Iio_mem_nhds (by norm_num : |(0:ℝ)| < 1))
    filter_upwards [hn.filter_mono (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))] with b hb
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := hδ.trans ht.1
    have hbt : |b*t| ≤ T := by
      rw [abs_mul, abs_of_pos ht']; exact (mul_le_of_le_one_left ht'.le hb.le).trans ht.2
    exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hC _ (abs_le.mp hbt)) (norm_nonneg _))
  · exact Eventually.of_forall fun t => by
      have h : Tendsto (fun b : ℝ => readout (b*t)) (𝓝[≠] 0) (𝓝 (readout (0*t))) :=
        (readout_continuous.comp (continuous_id.mul continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hzero : readout ((0:ℝ)*t) = 1/3 := by rw [zero_mul, readout, Function.update_self]
      rw [hzero] at h
      exact h.const_mul (W t)

/-- The actual B² coefficient at every fixed positive proper-time window. -/
theorem raw_log (e m : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hT : δ < T) :
    Tendsto (fun B => action m δ T (e*B) / B^2) (𝓝[≠] (0:ℝ))
      (𝓝 (e^2/(24*π^2) * ∫ t in δ..T, exp (-t*m^2)/t)) := by
  rw [intervalIntegral.integral_of_le hT.le]
  by_cases he : e = 0
  · simp [he, action, bracket]
  have hsel : Tendsto (fun B : ℝ => e*B) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hn : ∀ᶠ B : ℝ in 𝓝[≠] 0, B ≠ 0 := self_mem_nhdsWithin
    refine ⟨?_, hn.mono fun B hB => mul_ne_zero he hB⟩
    simpa using (continuous_const.mul continuous_id : Continuous (fun B : ℝ => e*B)).continuousAt
      (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
  have h := ((field_coefficient m (T := T) hδ).comp hsel).const_mul (e^2)
  rw [show e^2/(24*π^2) * (∫ t in Ioc δ T, exp (-t*m^2)/t) =
      e^2 * (1/(24*π^2) * (∫ t in Ioc δ T, exp (-t*m^2)/t)) by ring]
  apply h.congr
  intro B
  dsimp; rw [mul_pow]; field_simp [he]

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
