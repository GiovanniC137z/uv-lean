import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import UV.ContinueNormalHolonomyBridgeLaw
import Mathlib.Tactic

/-! Short-time limits for the killed radial integral. The angular
series is summed over all integers. The fluctuation law may be any
probability measure on continuous real paths. Identifying the specific
heat semigroup with this integral is a separate problem. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace UV.ContinueNormalHolonomy
open private magneticTailBound from UV.ContinueNormalHolonomyMagnetic
open private normalGauss_int_summable from UV.ContinueNormalHolonomyTheta

theorem theta_zero_limit :
    Tendsto (fun t : ℝ => √t * normalTheta t 0) (𝓝[>] 0) (𝓝 (√π)) := by
  let f (t : ℝ) (j : ℤ) := exp (-(π^2/t) * (j:ℝ)^2)
  have lim : Tendsto (fun t => ∑' j, f t j) (𝓝[>] 0) (𝓝 (∑' j : ℤ, if j=0 then (1:ℝ) else 0)) := by
    apply tendsto_tsum_of_dominated_convergence (normalGauss_int_summable (by positivity : 0 < π^2))
    · intro j
      by_cases hj : j=0
      · simp [hj,f]
      rw [if_neg hj]
      have h : Tendsto (fun t : ℝ => (π^2/t)*(j:ℝ)^2) (𝓝[>] 0) atTop :=
        by simpa only [div_eq_mul_inv] using ((tendsto_inv_nhdsGT_zero.const_mul_atTop
          (by positivity : 0 < π^2)).atTop_mul_const (show 0<(j:ℝ)^2 by positivity))
      simpa [f,Function.comp_def] using Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds zero_lt_one)] with t ht hu j
      have hp : 0<t := ht
      rw [Real.norm_of_nonneg (exp_pos _).le]
      apply exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (neg_le_neg ((le_div_iff₀ hp).mpr
        (mul_le_of_le_one_right (sq_nonneg _) (le_of_lt hu)))) (sq_nonneg _)
  simp only [tsum_ite_eq] at lim
  have hl := lim.const_mul (√π)
  rw [mul_one] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0<t := ht
  rw [normalTheta_poisson hp,←mul_assoc,←sqrt_mul hp.le,mul_div_cancel₀ _ hp.ne']
  simp [f,neg_div]

abbrev HeatPath := C(ℝ,ℝ)

local instance : MeasurableSpace HeatPath := borel _
local instance : BorelSpace HeatPath := ⟨rfl⟩
abbrev Sample := ℝ × HeatPath

def radius (t : ℝ) (z : Sample) (u : ℝ) := z.1 + √t * z.2 u
def live (t : ℝ) := {z : Sample | MapsTo (radius t z) (Icc 0 1) (Ioo 0 1)}
def clock (n : ℕ) (t : ℝ) (z : Sample) :=
  ∫ u in Icc (0:ℝ) 1, ((radius t z u)^n)⁻¹

theorem live_open (t : ℝ) : IsOpen (live t) := by
  let g : C(Sample × ℝ,ℝ) := ⟨fun p => radius t p.1 p.2, by unfold radius; fun_prop⟩
  exact (ContinuousMap.isOpen_setOf_mapsTo isCompact_Icc isOpen_Ioo).preimage g.curry.continuous

theorem clock_measurable (n : ℕ) (t : ℝ) : Measurable (clock n t) := by
  have h : Measurable (fun p : Sample × ℝ => ((radius t p.1 p.2)^n)⁻¹) := by
    have hc : Continuous (fun p : Sample × ℝ => radius t p.1 p.2) := by unfold radius; fun_prop
    exact (hc.measurable.pow_const _).inv
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem clock_lower {t : ℝ} {z : Sample} (hz : z ∈ live t) (n : ℕ) :
    1 ≤ clock n t z := by
  have h : ContinuousOn (fun u => ((radius t z u)^n)⁻¹) (Icc 0 1) :=
    (show Continuous (fun u => (radius t z u)^n) by unfold radius; fun_prop).continuousOn.inv₀
      (fun u hu => (pow_pos (hz hu).1 n).ne')
  have e : (∫ _ in Icc (0:ℝ) 1, (1:ℝ)) = 1 := by simp
  rw [←e]
  apply setIntegral_mono_on (integrableOn_const (by simp) (by simp))
    (h.integrableOn_compact isCompact_Icc) measurableSet_Icc
  intro u hu
  exact one_le_inv₀ (pow_pos (hz hu).1 n) |>.mpr
    (pow_le_one₀ (hz hu).1.le (hz hu).2.le)

theorem clock_limit (z : Sample) (hz : 0 < z.1) (n : ℕ) :
    Tendsto (fun t => clock n t z) (𝓝[>] 0) (𝓝 ((z.1^n)⁻¹)) := by
  obtain ⟨K,hK⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (f:=z.2) z.2.continuous.continuousOn
  have ht : Tendsto (fun t : ℝ => t^(4/3:ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Real.continuousAt_rpow_const (0:ℝ) (4/3:ℝ) (.inr (by norm_num))).tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with t h
      exact Real.rpow_pos_of_pos h _
  apply ((quarticBridgeInverseClock_tendsto hz z.2 z.2.continuous.measurable
    (by simpa only [Real.norm_eq_abs] using hK) n).comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with t h
  have hp : 0<t := h
  simp only [Function.comp_apply,clock,quarticBridgeInverseClock,radius,quarticBridgeRescaled,
    ← Real.rpow_mul hp.le, show (4/3:ℝ)*(3/8)=1/2 by norm_num,Real.sqrt_eq_rpow]

theorem eventual_live (z : Sample) (hz : z.1 ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), z ∈ live t := by
  let g : C(ℝ × ℝ,ℝ) := ⟨fun p => radius p.1 z p.2, by unfold radius; fun_prop⟩
  have hh : MapsTo (g.curry 0) (Icc 0 1) (Ioo 0 1) := by
    intro u _
    change radius 0 z u ∈ _
    simpa [radius] using hz
  exact g.curry.continuous.continuousAt.continuousWithinAt
    ((ContinuousMap.isOpen_setOf_mapsTo isCompact_Icc isOpen_Ioo).mem_nhds hh)

def diagonal (t : ℝ) : Sample → ℝ := (live t).indicator fun z =>
  (√t * normalTheta (t*clock 8 t z) 0) * exp (-(2*t*clock 2 t z)) / (2*√π)

theorem diagonal_limit (z : Sample) (hz : z.1 ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun t => diagonal t z) (𝓝[>] 0) (𝓝 (z.1^4/2)) := by
  have hp := hz.1
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have c := clock_limit z hp 8
  have h : Tendsto (fun t => t * clock 8 t z) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.mul c,?_⟩
    filter_upwards [self_mem_nhdsWithin,eventual_live z hz] with t h hs
    exact mul_pos h (zero_lt_one.trans_le (clock_lower hs _))
  have kill : Tendsto (fun t => exp (-(2*t*clock 2 t z))) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp (((ht.const_mul 2).mul (clock_limit z hp 2)).neg)
  have lim := (((theta_zero_limit.comp h).div c.sqrt (by positivity)).mul kill).div_const (2*√π)
  have eq : √((z.1^8)⁻¹) = (z.1^4)⁻¹ := by
    rw [sqrt_inv,show z.1^8=(z.1^4)^2 by ring,sqrt_sq (by positivity)]
  rw [eq,show √π / (z.1^4)⁻¹ * 1 / (2*√π) = z.1^4/2 by field_simp] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin,eventual_live z hz] with t h hs
  have ht : 0<t := h
  have hc := zero_lt_one.trans_le (clock_lower hs 8)
  simp only [Pi.div_apply,Function.comp_apply,diagonal,indicator_of_mem hs,sqrt_mul ht.le]
  field_simp

set_option maxHeartbeats 800000 in
theorem diagonal_measurable {t : ℝ} (ht : 0<t) : Measurable (diagonal t) := by
  let v := fun z => max t (t*clock 8 t z)
  have hm : Measurable fun z => normalTheta (v z) 0 :=
    (show Continuous (fun x => normalTheta (max t x) 0) from continuous_iff_continuousAt.mpr
      fun x => (normalTheta_continuousAt (ht.trans_le (le_max_left t x)) 0).comp
      (continuous_const.max continuous_id).continuousAt).measurable.comp
      (measurable_const.mul (clock_measurable 8 t))
  have e : diagonal t = (live t).indicator (fun z =>
      (√t * normalTheta (v z) 0) * exp (-(2*t*clock 2 t z)) / (2*√π)) := by
    apply Set.indicator_congr
    intro z hz
    dsimp only
    rw [show v z = t*clock 8 t z from max_eq_right (le_mul_of_one_le_right ht.le (clock_lower hz 8))]
  rw [e]
  have := clock_measurable 2 t
  apply Measurable.indicator _ (live_open t).measurableSet
  exact ((measurable_const.mul hm).mul (measurable_const.mul this).neg.exp).div_const _

theorem diagonal_bound {t : ℝ} (ht : 0<t) (z : Sample) :
    0 ≤ diagonal t z ∧ diagonal t z ≤ √t * normalTheta t 0 / (2*√π) := by
  have nn (s) : 0 ≤ normalTheta s 0 := tsum_nonneg fun _ => (exp_pos _).le
  by_cases hz : z ∈ live t
  · rw [diagonal,indicator_of_mem hz]
    have lo := clock_lower hz 8
    have hp : 0<t*clock 8 t z := mul_pos ht (by linarith)
    have mono : normalTheta (t*clock 8 t z) 0 ≤ normalTheta t 0 := by
      simp only [normalTheta,sub_zero]
      exact (normalGauss_int_summable hp).tsum_le_tsum (fun i => exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (le_mul_of_one_le_right ht.le lo))
          (sq_nonneg _))) (normalGauss_int_summable ht)
    have cp := zero_lt_one.trans_le (clock_lower hz 2)
    have p := nn (t*clock 8 t z)
    refine ⟨by positivity,div_le_div_of_nonneg_right ?_ (by positivity)⟩
    exact (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity)))).trans (mul_le_mul_of_nonneg_left mono (sqrt_nonneg _))
  · rw [diagonal,indicator_of_notMem hz]
    have := nn t
    exact ⟨le_rfl,by positivity⟩

def samples (μ : Measure HeatPath) := (volume.restrict (Ioo (0:ℝ) 1)).prod μ

instance finite_samples (μ : Measure HeatPath) [IsProbabilityMeasure μ] :
    IsFiniteMeasure (samples μ) := by
  unfold samples
  infer_instance

/-- The time-scaled trace uses the killed radius, both inverse clocks,
and the entire periodic angular sum. The normalization is independent
of the particular probability law on continuous fluctuations. -/
theorem normal_trace_limit (μ : Measure HeatPath) [IsProbabilityMeasure μ] :
    Tendsto (fun t => ∫ z, diagonal t z ∂samples μ) (𝓝[>] 0) (𝓝 (1/10)) := by
  have hlim : ∀ᵐ z ∂samples μ, Tendsto (fun t => diagonal t z) (𝓝[>] 0) (𝓝 (z.1^4/2)) := by
    have h : ∀ᵐ z ∂samples μ, z.1 ∈ Ioo (0:ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    exact h.mono fun z hz => diagonal_limit z hz
  have he : (∫ z, z.1^4/2 ∂samples μ) = 1/10 := by
    unfold samples
    rw [integral_fun_fst (fun r : ℝ => r^4/2),setIntegral_congr_set Ioo_ae_eq_Ioc,
      ←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_div,integral_pow]
    norm_num
  rw [←he]
  refine tendsto_integral_filter_of_norm_le_const ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (diagonal_measurable ht).aestronglyMeasurable
  · refine ⟨(√π+1)/(2*√π),?_⟩
    filter_upwards [self_mem_nhdsWithin,theta_zero_limit.eventually
      (gt_mem_nhds (lt_add_one (√π)))] with t ht hu
    exact ae_of_all _ fun z => by
      obtain ⟨h₁,h₂⟩ := diagonal_bound ht z
      rw [Real.norm_of_nonneg h₁]
      exact h₂.trans (div_le_div_of_nonneg_right (le_of_lt hu) (by positivity))

theorem small_clock_loss (b : ℝ) :
    Tendsto (scalarMagneticLoss b) (𝓝[>] 0) (𝓝 (scalarMagneticQuadratic*b^2)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have sm : ∀ᶠ t in 𝓝[>] (0:ℝ), |b*t| < 1 := by
    exact ((ht.const_mul b).abs).eventually (gt_mem_nhds (by simp : |b*0| < 1))
  have lim := (ht.pow 2).const_mul ((magneticTailBound / (4*π)^2)*b^4)
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at lim
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [self_mem_nhdsWithin,sm,lim.eventually (gt_mem_nhds he)] with t h hs he'
  rw [Real.dist_eq]
  exact (scalarMagneticLoss_uniform h hs.le).trans_lt he'

/-- The diffusion rate is sampled on the path, not frozen at the start. -/
def duration (κ : ℝ → ℝ) (t : ℝ) (z : Sample) :=
  t * scalarHorizontalClock κ (radius t z) 1

theorem duration_measurable {κ : ℝ → ℝ} (hκ : Measurable κ) (t : ℝ) :
    Measurable (duration κ t) := by
  have h : Continuous (fun p : Sample × ℝ => radius t p.1 p.2) := by unfold radius; fun_prop
  exact measurable_const.mul (hκ.comp h.measurable).stronglyMeasurable.integral_prod_right'.measurable

theorem duration_bounds {κ : ℝ → ℝ} (hκ : Measurable κ) {c C : ℝ} (hc : 0<c)
    (bound : ∀ r ∈ Ioo (0:ℝ) 1, c ≤ κ r ∧ κ r ≤ C)
    {t : ℝ} (ht : 0<t) {z : Sample} (hz : z ∈ live t) :
    0 < duration κ t z ∧ duration κ t z ≤ C*t := by
  have h := scalarHorizontalClock_bounds κ (radius t z) hκ
    (show Continuous (radius t z) by unfold radius; fun_prop).measurable zero_lt_one hc
      (fun _ hu => bound _ (hz hu))
  simp only [mul_one] at h
  exact ⟨mul_pos ht (hc.trans_le h.1), by
    unfold duration
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left h.2 ht.le⟩

/-- Absolute trace test with the horizontal clock left inside the integral. -/
theorem weighted_trace_limit (μ : Measure HeatPath) [IsProbabilityMeasure μ]
    {κ : ℝ → ℝ} (hκ : Measurable κ) {c C : ℝ} (hc : 0<c)
    (bound : ∀ r ∈ Ioo (0:ℝ) 1, c ≤ κ r ∧ κ r ≤ C)
    (f : ℝ → ℝ) (hf : Measurable f) {a : ℝ} (ha : Tendsto f (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t => ∫ z, diagonal t z * f (duration κ t z) ∂samples μ)
      (𝓝[>] 0) (𝓝 (a/10)) := by
  have ht : Tendsto (fun t : ℝ => C*t) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h.const_mul C
  have hlim : ∀ᵐ z ∂samples μ, Tendsto (fun t => diagonal t z * f (duration κ t z))
      (𝓝[>] 0) (𝓝 (z.1^4 / 2 * a)) := by
    have h : ∀ᵐ z ∂samples μ, z.1 ∈ Ioo (0:ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h] with z hz
    have hd : Tendsto (fun t => duration κ t z) (𝓝[>] 0) (𝓝[>] 0) := by
      have e : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < duration κ t z ∧ duration κ t z ≤ C*t := by
        filter_upwards [self_mem_nhdsWithin,eventual_live z hz] with t h h'
        exact duration_bounds hκ hc bound h h'
      exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds ht (e.mono fun _ h => h.1.le) (e.mono fun _ h => h.2),
        e.mono fun _ h => h.1⟩
    exact (diagonal_limit z hz).mul (ha.comp hd)
  obtain ⟨δ,hδ,hfδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (ha.abs.eventually (gt_mem_nhds (lt_add_one |a|)))
  have he : (∫ z, z.1^4 / 2 * a ∂samples μ) = a/10 := by
    unfold samples
    rw [integral_mul_const,integral_fun_fst (fun r : ℝ => r^4/2),
      setIntegral_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_div,integral_pow]
    norm_num
    ring
  rw [←he]
  refine tendsto_integral_filter_of_norm_le_const ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with t h
    exact ((diagonal_measurable h).mul (hf.comp (duration_measurable hκ t))).aestronglyMeasurable
  · refine ⟨(√π+1)/(2*√π) * (|a|+1),?_⟩
    filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hδ),
      theta_zero_limit.eventually (gt_mem_nhds (lt_add_one (√π)))] with t h hd hu
    refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ live t
    · obtain ⟨h₁,h₂⟩ := diagonal_bound h z
      obtain ⟨hp,hw⟩ := duration_bounds hκ hc bound h hz
      rw [norm_mul,Real.norm_of_nonneg h₁,Real.norm_eq_abs]
      exact mul_le_mul (h₂.trans (div_le_div_of_nonneg_right (le_of_lt hu) (by positivity)))
        (le_of_lt (hfδ (show duration κ t z ∈ Ioo 0 δ from ⟨hp, hw.trans_lt hd⟩)))
        (abs_nonneg _) (by positivity)
    · rw [diagonal,indicator_of_notMem hz,zero_mul,norm_zero]
      positivity

theorem magnetic_trace_asymptotic (μ : Measure HeatPath) [IsProbabilityMeasure μ]
    {κ : ℝ → ℝ} (hκ : Measurable κ) {c C : ℝ} (hc : 0<c)
    (bound : ∀ r ∈ Ioo (0:ℝ) 1, c ≤ κ r ∧ κ r ≤ C) (b : ℝ) :
    Tendsto (fun t => ∫ z, diagonal t z * scalarMagneticLoss b (duration κ t z) ∂samples μ)
      (𝓝[>] 0) (𝓝 (b^2/(60*(4*π)^2))) := by
  convert weighted_trace_limit μ hκ hc bound _ (scalarMagneticLoss_measurable b)
    (small_clock_loss b) using 2
  unfold scalarMagneticQuadratic
  ring

open private scalarSinhCardinal_eq scalarSinhCardinal_expand from UV.ContinueNormalHolonomyMagnetic

private def shape (x : ℝ) := scalarMagneticLoss x 1
private def reduced := dslope (dslope shape 0) 0

private theorem shape_analytic : AnalyticAt ℝ shape 0 := by
  have e : scalarSinhCardinal = dslope Real.sinh 0 := by
    funext x
    by_cases hx : x=0
    · rw [hx,dslope_same,Real.deriv_sinh,cosh_zero,scalarSinhCardinal_expand]
      norm_num
    rw [scalarSinhCardinal_eq x hx,dslope_of_ne _ hx,slope_def_field,sinh_zero,sub_zero,sub_zero]
  have a : AnalyticAt ℝ scalarSinhCardinal 0 := by
    rw [e]
    obtain ⟨p,hp⟩ := (Real.analyticAt_sinh : AnalyticAt ℝ Real.sinh 0)
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  have h := a.inv (by rw [scalarSinhCardinal_expand]; norm_num)
  unfold shape
  simp only [scalarMagneticLoss,scalarMagneticDiagonal,mul_one]
  exact analyticAt_const.sub (h.div analyticAt_const (by positivity))

private theorem scaled_shape (b s : ℝ) :
    shape (b*s) = s^2 * scalarMagneticLoss b s := by
  by_cases hs : s=0
  · simp [hs,shape,scalarMagneticLoss]
  simp only [shape,scalarMagneticLoss,scalarMagneticDiagonal,zero_mul,mul_one]
  field_simp

private theorem shape_slope_zero : dslope shape 0 0 = 0 := by
  obtain ⟨_,h⟩ := shape_analytic
  have hd := h.has_fpower_series_dslope_fslope.continuousAt
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  apply tendsto_nhds_unique (hd.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  have lim := ht.mul (small_clock_loss 1)
  rw [zero_mul] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ne := (show 0<t from ht).ne'
  have e := scaled_shape 1 t
  rw [one_mul] at e
  rw [dslope_of_ne _ ne,slope_def_field,e,show shape 0=0 by simp [shape,scalarMagneticLoss],sub_zero,sub_zero]
  field_simp

private theorem reduced_loss (b : ℝ) {s : ℝ} (hs : 0<s) :
    b^2 * reduced (b*s) = scalarMagneticLoss b s := by
  by_cases hb : b=0
  · simp [hb,scalarMagneticLoss]
  have ne := mul_ne_zero hb hs.ne'
  rw [reduced,dslope_of_ne _ ne,slope_def_field,shape_slope_zero,dslope_of_ne _ ne,slope_def_field,
    scaled_shape,show shape 0=0 by simp [shape,scalarMagneticLoss],sub_zero,sub_zero,sub_zero]
  field_simp

private theorem reduced_series :
    ∃ a : ℕ → ℝ, a 0 = scalarMagneticQuadratic ∧
      ∀ᶠ x in 𝓝 (0:ℝ), HasSum (fun k => x^k * a k) (reduced x) := by
  obtain ⟨p,h⟩ := shape_analytic
  have hr : HasFPowerSeriesAt reduced p.fslope.fslope 0 :=
    h.has_fpower_series_dslope_fslope.has_fpower_series_dslope_fslope
  have he : reduced 0 = scalarMagneticQuadratic := by
    apply tendsto_nhds_unique (hr.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
    have hl := small_clock_loss 1
    rw [one_pow,mul_one] at hl
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using (reduced_loss 1 hx).symm
  refine ⟨p.fslope.fslope.coeff,?_,?_⟩
  · rw [←he,←hr.coeff_zero (fun _ => (1:ℝ)),FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    simp
  · simpa only [zero_add,smul_eq_mul] using hasFPowerSeriesAt_iff.mp hr

/-- Use zero at nonpositive times to obtain joint measurability. -/
private theorem joint_diagonal :
    Measurable (fun p : ℝ × Sample => if 0 < p.1 then diagonal p.1 p.2 else 0) := by
  classical
  let g : C((ℝ × Sample) × ℝ,ℝ) :=
    ⟨fun p => radius p.1.1 p.1.2 p.2, by unfold radius; fun_prop⟩
  let A := {p : ℝ × Sample | 0 < p.1 ∧ p.2 ∈ live p.1}
  have hA : MeasurableSet A := ((isOpen_lt continuous_const continuous_fst).inter
    ((ContinuousMap.isOpen_setOf_mapsTo isCompact_Icc isOpen_Ioo).preimage
      g.curry.continuous)).measurableSet
  have hc (n : ℕ) : Measurable (fun p : ℝ × Sample => clock n p.1 p.2) :=
    (g.continuous.measurable.pow_const n).inv.stronglyMeasurable.integral_prod_right'.measurable
  let v (p : ℝ × Sample) := if p ∈ A then p.1*clock 8 p.1 p.2 else 1
  have hv : Measurable v := Measurable.ite hA (measurable_fst.mul (hc 8)) measurable_const
  have hm : Measurable (fun p => normalTheta (v p) 0) := by
    simp only [normalTheta, sub_zero]
    apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℤ))
      (f := fun (I : Finset ℤ) p => ∑ j ∈ I, exp (-(v p) * (j:ℝ)^2))
      (fun I => Finset.measurable_sum I (fun _ _ => (hv.neg.mul measurable_const).exp))
    apply tendsto_pi_nhds.mpr
    intro p
    have hp : 0 < v p := by
      unfold v
      split_ifs with h
      · exact mul_pos h.1 (zero_lt_one.trans_le (clock_lower h.2 _))
      exact zero_lt_one
    exact (normalGauss_int_summable hp).hasSum
  convert ((((measurable_fst.sqrt.mul hm).mul
    (((measurable_const (a:=(2:ℝ))).mul measurable_fst).mul (hc 2)).neg.exp).div_const
      (2*√π)).indicator hA) using 1
  funext p
  by_cases ht : 0<p.1
  · by_cases hz : p.2 ∈ live p.1 <;> simp [diagonal,A,v,ht,hz,Set.indicator]
  simp [ht,A,Set.indicator]

/-- Coefficient of b^(k+2) in the actual (unscaled) path trace. -/
def bridgeCoeff (μ : Measure HeatPath) (κ : ℝ → ℝ) (a : ℝ) (k : ℕ) (t : ℝ) :=
  (∫ z, diagonal t z * (duration κ t z ^ k * a) ∂samples μ) / t

theorem bridgeCoeff_integrable (μ : Measure HeatPath) [IsProbabilityMeasure μ]
    {κ : ℝ → ℝ} (hκ : Measurable κ) {c C : ℝ} (hc : 0<c)
    (bound : ∀ r ∈ Ioo (0:ℝ) 1, c ≤ κ r ∧ κ r ≤ C) :
    ∃ T : ℝ, 0 < T ∧ ∀ k : ℕ, 2 ≤ k → ∀ a : ℝ,
      IntegrableOn (fun t => bridgeCoeff μ κ a k t / t) (Ioo 0 T) := by
  obtain ⟨T,hT,hθ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (theta_zero_limit.eventually (gt_mem_nhds (lt_add_one (√π))))
  refine ⟨min T 1,lt_min hT zero_lt_one,?_⟩
  intro k hk a
  let D := (√π+1)/(2*√π)
  let I := Ioo (0:ℝ) (min T 1)
  let F (p : ℝ × Sample) := (if 0 < p.1 then diagonal p.1 p.2 else 0) *
    (duration κ p.1 p.2 ^ k * a) / p.1 / p.1
  have hm : Measurable F := by
    have h : Continuous (fun p : (ℝ × Sample) × ℝ => radius p.1.1 p.1.2 p.2) := by
      unfold radius; fun_prop
    have hd : Measurable (fun p : ℝ × Sample => duration κ p.1 p.2) :=
      measurable_fst.mul (hκ.comp h.measurable).stronglyMeasurable.integral_prod_right'.measurable
    exact ((joint_diagonal.mul ((hd.pow_const k).mul measurable_const)).div measurable_fst).div
      measurable_fst
  have hi : Integrable F ((volume.restrict I).prod (samples μ)) := by
    haveI : IsFiniteMeasure (volume.restrict I) := by unfold I; infer_instance
    refine (integrable_const (D*C^k*|a|)).mono' hm.aestronglyMeasurable ?_
    have hC : 0<C := hc.trans_le ((bound (1/2) (by constructor <;> norm_num)).1.trans
      (bound (1/2) (by constructor <;> norm_num)).2)
    have hD : 0<D := by unfold D; positivity
    have he : ∀ᵐ p ∂(volume.restrict I).prod (samples μ), p.1 ∈ I :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [he] with p hp
    have ht := hp.1
    simp only [F,if_pos ht]
    by_cases hz : p.2 ∈ live p.1
    · obtain ⟨hn,hd⟩ := diagonal_bound ht p.2
      have hu : diagonal p.1 p.2 ≤ D := hd.trans (div_le_div_of_nonneg_right
        (le_of_lt (hθ (show p.1 ∈ Ioo 0 T from ⟨ht,hp.2.trans_le (min_le_left _ _)⟩))) (by positivity))
      obtain ⟨hs,hw⟩ := duration_bounds hκ hc bound ht hz
      have hpw := (pow_le_pow_left₀ hs.le hw k).trans (show (C*p.1)^k ≤ C^k*p.1^2 by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le
          (hp.2.le.trans (min_le_right _ _)) hk) (by positivity))
      rw [Real.norm_eq_abs,abs_div,abs_div,abs_mul,abs_of_nonneg hn,abs_mul,abs_of_pos (pow_pos hs k),
        abs_of_pos ht,div_le_iff₀ ht,div_le_iff₀ ht]
      exact (mul_le_mul hu (mul_le_mul_of_nonneg_right hpw (abs_nonneg _)) (by positivity)
        hD.le).trans_eq (by ring)
    rw [diagonal,indicator_of_notMem hz,zero_mul,zero_div,zero_div,norm_zero]
    positivity
  apply hi.integral_prod_left.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simp only [F,if_pos ht.1,integral_div,bridgeCoeff]

/-- A convergent expansion of the unscaled magnetic trace. Its first term
uses exactly the undressed trace. All coefficients from degree four onward
are integrable with the bare proper-time measure on one common interval. -/
theorem magnetic_trace_series (μ : Measure HeatPath) [IsProbabilityMeasure μ]
    {κ : ℝ → ℝ} (hκ : Measurable κ) {c C : ℝ} (hc : 0<c)
    (bound : ∀ r ∈ Ioo (0:ℝ) 1, c ≤ κ r ∧ κ r ≤ C) :
    ∃ (a : ℕ → ℝ) (T : ℝ), 0 < T ∧ a 0 = scalarMagneticQuadratic ∧
      (∀ k : ℕ, 2 ≤ k → IntegrableOn (fun t => bridgeCoeff μ κ (a k) k t / t) (Ioo 0 T)) ∧
      ∀ t : ℝ, 0 < t → ∀ᶠ b in 𝓝 (0:ℝ),
        HasSum (fun k => b^(k+2) * bridgeCoeff μ κ (a k) k t)
          ((∫ z, diagonal t z * scalarMagneticLoss b (duration κ t z) ∂samples μ) / t) := by
  obtain ⟨a,ha,hs⟩ := reduced_series
  obtain ⟨T,hT,hk⟩ := bridgeCoeff_integrable μ hκ hc bound
  refine ⟨a,T,hT,ha,fun k h => hk k h _,?_⟩
  intro t ht
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp hs
  let r := δ/2
  have hr : 0<r := half_pos hδ
  have hr' : r<δ := half_lt_self hδ
  have hsum := (hball (show dist r 0 < δ by simpa [Real.dist_eq,abs_of_pos hr])).summable.norm
  have hl : Tendsto (fun b : ℝ => |b| * (C*t)) (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_id (x:=𝓝 (0:ℝ))).abs.mul_const (C*t))
  filter_upwards [hl.eventually (gt_mem_nhds hr)] with b hb
  let D := √t * normalTheta t 0 / (2*√π)
  have hD : 0 ≤ D := (diagonal_bound ht ((0:ℝ),0)).1.trans (diagonal_bound ht ((0:ℝ),0)).2
  let F (k : ℕ) (z : Sample) := diagonal t z * b^2 * ((b*duration κ t z)^k * a k)
  have major : Summable (fun k => D*b^2*‖r^k*a k‖) := hsum.mul_left _
  have inner : HasSum (fun k => ∫ z, F k z ∂samples μ)
      (∫ z, diagonal t z * scalarMagneticLoss b (duration κ t z) ∂samples μ) := by
    apply hasSum_integral_of_dominated_convergence (fun k _ => D*b^2*‖r^k*a k‖)
      _ _ (ae_of_all _ fun _ => major) (integrable_const _)
    · refine ae_of_all _ fun z => ?_
      by_cases hz : z ∈ live t
      · obtain ⟨hp,hu⟩ := duration_bounds hκ hc bound ht hz
        have hd : dist (b*duration κ t z) 0 < δ := by
          rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos hp]
          exact ((mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans (le_of_lt hb)).trans_lt hr'
        have H := (hball hd).mul_left (diagonal t z * b^2)
        rw [mul_assoc, reduced_loss b hp] at H
        exact H
      simpa [F,diagonal,hz] using (hasSum_zero (α:=ℝ) (β:=ℕ))
    · intro k
      exact (((diagonal_measurable ht).mul_const _).mul
        (((measurable_const.mul (duration_measurable hκ t)).pow_const k).mul_const _)).aestronglyMeasurable
    · intro k
      refine ae_of_all _ fun z => ?_
      by_cases hz : z ∈ live t
      · obtain ⟨hp,hu⟩ := duration_bounds hκ hc bound ht hz
        have hbr : |b*duration κ t z| ≤ r := by
          rw [abs_mul,abs_of_pos hp]
          exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans (le_of_lt hb)
        obtain ⟨hn,hd⟩ := diagonal_bound ht z
        simp only [F,Real.norm_eq_abs,abs_mul (diagonal t z * b^2), abs_mul (diagonal t z),
          abs_of_nonneg hn,abs_of_nonneg (sq_nonneg b),abs_mul (_^k), abs_pow,abs_of_pos hr]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hd (sq_nonneg b))
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hbr k) (abs_nonneg _))
          (by positivity) (by positivity)
      simp only [F,diagonal,indicator_of_notMem hz,zero_mul,norm_zero]
      positivity
  apply (inner.div_const t).congr_fun
  intro k
  rw [bridgeCoeff,←mul_div_assoc,←integral_const_mul]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  simp only [F,mul_pow,pow_add]
  ring

end UV.ContinueNormalHolonomy
