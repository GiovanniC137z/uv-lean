import UV.MeasuredFinishDuration
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The hard Euclidean current normalized by the unmarked vacuum.
The final proper-time integral is extended nonnegative, so a divergent
vacuum cannot be mistaken for a zero Bochner integral. -/
noncomputable section
namespace UV.MeasuredFinish
open MeasureTheory Set Real Filter
open scoped ENNReal Topology

def betaParameter (x : ℝ) := x*(1-x)
def heatProfile (y x : ℝ) := betaParameter x * exp (-y * betaParameter x)
def heatH (y : ℝ) := ∫ x in Ioc (0:ℝ) 1, heatProfile y x

theorem beta_bounds {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    0≤betaParameter x ∧ betaParameter x ≤ 1 := by
  unfold betaParameter
  exact ⟨mul_nonneg hx.1.le (sub_nonneg.mpr hx.2),
    mul_le_one₀ hx.2 (sub_nonneg.mpr hx.2) (sub_le_self _ hx.1.le)⟩

theorem heatH_nonneg (y : ℝ) : 0≤heatH y := by
  exact setIntegral_nonneg measurableSet_Ioc fun _ hx =>
    mul_nonneg (beta_bounds hx).1 (exp_pos _).le

theorem heatH_measurable : Measurable heatH := by
  have h : Measurable (Function.uncurry heatProfile) := by
    unfold Function.uncurry heatProfile betaParameter; fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

def halfScale (y v : ℝ) := if v≤y/2 then
    2 * (v*(1-v/y)) * exp (-(v*(1-v/y))) else 0

theorem heat_profile_change {y : ℝ} (hy : 0<y) :
    y^2*heatH y = ∫ v in Ioi 0, halfScale y v := by
  have hc : Continuous (heatProfile y) := by unfold heatProfile betaParameter; fun_prop
  have hs : (∫ x in (0:ℝ)..1/2, heatProfile y x) =
      ∫ x in (1/2:ℝ)..1, heatProfile y x := by
    have h := intervalIntegral.integral_comp_sub_left (heatProfile y) (a:=0) (b:=1/2) 1
    rw [show (1:ℝ)-1/2=1/2 by norm_num,sub_zero] at h
    rw [←h]
    apply intervalIntegral.integral_congr
    intro x _
    unfold heatProfile betaParameter; simp [mul_comm]
  have hH : heatH y = 2 * ∫ x in (0:ℝ)..1/2, heatProfile y x := by
    rw [heatH,←intervalIntegral.integral_of_le zero_le_one,←intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ (1/2)) (hc.intervalIntegrable _ _),←hs,two_mul]
  have hs' : halfScale y = (Iic (y/2)).indicator (fun v => 2*y*heatProfile y (v/y)) := by
    funext v
    simp only [halfScale,Set.indicator,mem_Iic]
    split
    · have e : y*betaParameter (v/y) = v*(1-v/y) := by unfold betaParameter; field_simp
      rw [heatProfile,neg_mul,e,←mul_assoc (2*y),mul_assoc 2 y,e]
    · rfl
  rw [hH,hs',integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    inter_comm,Ioi_inter_Iic,←intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤y/2),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div (heatProfile y) hy.ne',
    zero_div,show y/2/y=1/(2:ℝ) by field_simp,smul_eq_mul]
  ring

theorem half_scale_bound {y v : ℝ} (hy : 0<y) (hv : 0<v) :
    ‖halfScale y v‖ ≤ 2*(v^1*exp (-(1/2)*v)) := by
  rw [Real.norm_eq_abs,halfScale,pow_one]
  split
  next h =>
    have lo : 1/2 ≤ 1-v/y := by have : v/y≤1/2 := by rw [div_le_iff₀ hy]; linarith
                                linarith
    have up : 1-v/y≤1 := sub_le_self _ (by positivity)
    rw [abs_of_nonneg (by have : 0≤1-v/y := by linarith
                          positivity)]
    rw [←mul_assoc 2 v (exp _)]
    apply mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hv.le up) (by norm_num))
      (exp_le_exp.mpr (by nlinarith)) (by positivity) (by positivity)
  next => rw [abs_zero]; positivity

theorem heatH_bound {y : ℝ} (hy : 0<y) : y^2*heatH y ≤ 8 := by
  rw [heat_profile_change hy]
  have hi := (exponential_natural_moment_integrable 1 (show 0<(1/2:ℝ) by norm_num)).const_mul 2
  apply le_trans (le_abs_self _)
  rw [←Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le hi (ae_restrict_mem measurableSet_Ioi |>.mono
    fun v hv => half_scale_bound hy hv))
  rw [integral_const_mul,exponential_natural_moment_integral _ (by norm_num : 0<(1/2:ℝ))]
  norm_num

theorem heatH_limit : Tendsto (fun y => y^2*heatH y) atTop (𝓝 2) := by
  have hi := (exponential_natural_moment_integrable 1 (show 0<(1/2:ℝ) by norm_num)).const_mul 2
  have e : (2:ℝ)=(∫ v in Ioi (0:ℝ), 2*(v^1*exp (-1*v))) := by
    rw [integral_const_mul,exponential_natural_moment_integral 1 zero_lt_one]; norm_num
  rw [e]
  apply Tendsto.congr' (f₁:=fun y => ∫ v in Ioi (0:ℝ), halfScale y v)
    ((eventually_gt_atTop 0).mono fun _ hy => (heat_profile_change hy).symm)
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
    have h : Tendsto (fun y => v*(1-v/y)) atTop (𝓝 v) := by
      simpa using (tendsto_const_nhds (x:=v)).mul
        ((tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_const_nhds.div_atTop (a:=v) tendsto_id))
    apply Tendsto.congr' (f₁:=fun y => 2*(v*(1-v/y))*exp (-(v*(1-v/y))))
    · filter_upwards [eventually_ge_atTop (2*v)] with y hy
      rw [halfScale,if_pos (by linarith)]
    · simpa [mul_assoc] using (h.const_mul 2).mul h.neg.rexp
  · filter_upwards with y
    apply Measurable.aestronglyMeasurable
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) measurable_const
  · filter_upwards [eventually_gt_atTop 0] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact half_scale_bound hy hv


variable {W : ℝ→ℝ≥0∞}

def vacuumScaled (W : ℝ→ℝ≥0∞) (X t : ℝ) :=
  W t * ENNReal.ofReal ((X*t)^2 * heatH (X*t))

theorem scaled_limit (hw : Measurable W) :
    Tendsto (fun X => ∫⁻ t in Ioi (0:ℝ), vacuumScaled W X t) atTop
      (𝓝 ((∫⁻ t in Ioi (0:ℝ), W t)*2)) := by
  have hm (X : ℝ) : Measurable (vacuumScaled W X) := hw.mul
    (Measurable.ennreal_ofReal ((by fun_prop : Measurable (fun t : ℝ => (X*t)^2)).mul
      (heatH_measurable.comp (measurable_const.mul measurable_id))))
  have hl : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), Tendsto (fun X => vacuumScaled W X t) atTop
      (𝓝 (W t*2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hh := heatH_limit.comp (tendsto_id.atTop_mul_const ht)
    have ho := (ENNReal.tendsto_ofReal hh)
    rw [ENNReal.ofReal_ofNat] at ho
    exact ENNReal.Tendsto.const_mul ho (Or.inl (by norm_num))
  rw [←lintegral_mul_const 2 hw]
  by_cases hf : (∫⁻ t in Ioi (0:ℝ), W t) ≠ ∞
  · apply tendsto_lintegral_filter_of_dominated_convergence (fun t => W t*8)
      (Eventually.of_forall hm) _ _ hl
    · filter_upwards [eventually_gt_atTop 0] with X hX
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      apply mul_le_mul_of_nonneg_left _ (zero_le _)
      simpa using ENNReal.ofReal_le_ofReal (heatH_bound (mul_pos hX ht))
    · rw [lintegral_mul_const 8 hw]
      exact ENNReal.mul_ne_top hf (by norm_num)
  · rw [not_ne_iff] at hf
    rw [tendsto_iff_seq_tendsto]
    intro u hu
    refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
    · apply le_trans _ (lintegral_liminf_le (μ:=volume.restrict (Ioi 0))
        (f:=fun n => vacuumScaled W (u n)) (fun _ => hm _))
      apply lintegral_mono_ae
      filter_upwards [hl] with t ht
      exact (ht.comp hu).liminf_eq.ge
    · rw [lintegral_mul_const 2 hw,hf,ENNReal.top_mul (by norm_num)]
      exact le_top

/-- W here includes the positive duration weight only. -/
def unmarked (W : ℝ→ℝ≥0∞) (m t : ℝ) :=
  W t * ENNReal.ofReal (exp (-(m^2*t))/t^3)

def heatPhoton (W : ℝ→ℝ≥0∞) (e m X : ℝ) :=
  ENNReal.ofReal (e^2/(2*π^2)) * ∫⁻ t in Ioi (0:ℝ),
    W t * ENNReal.ofReal (exp (-(m^2*t))/t * heatH (X*t))

theorem hard_vacuum_limit (hw : Measurable W) (e m : ℝ) :
    Tendsto (fun X => ENNReal.ofReal (X^2) * heatPhoton W e m X) atTop
      (𝓝 (ENNReal.ofReal (e^2/π^2) * ∫⁻ t in Ioi (0:ℝ), unmarked W m t)) := by
  have hm : Measurable (unmarked W m) := by unfold unmarked; fun_prop
  have h := ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal (e^2/(2*π^2))) (scaled_limit hm)
    (Or.inr ENNReal.ofReal_ne_top)
  have hc : ENNReal.ofReal (e^2/(2*π^2))*2 = ENNReal.ofReal (e^2/π^2) := by
    rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [mul_comm _ 2,←mul_assoc,hc] at h
  apply h.congr'
  filter_upwards with X
  rw [heatPhoton,mul_left_comm (ENNReal.ofReal (X^2)),
    ←lintegral_const_mul' (ENNReal.ofReal (X^2)) _ ENNReal.ofReal_ne_top]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0<t := ht
  rw [vacuumScaled,unmarked,mul_assoc,mul_left_comm (ENNReal.ofReal (X^2)),
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp


theorem hard_profile_integral (hw : Measurable W) (e m X : ℝ) :
    heatPhoton W e m X =
      ENNReal.ofReal (e^2/(2*π^2)) *
      ∫⁻ x in Ioc (0:ℝ) 1, ENNReal.ofReal (betaParameter x) *
        ∫⁻ t in Ioi (0:ℝ), W t * ENNReal.ofReal (exp (-(t*(m^2+betaParameter x*X)))/t) := by
  let f := fun x t => ENNReal.ofReal (betaParameter x) *
    (W t * ENNReal.ofReal (exp (-(t*(m^2+betaParameter x*X)))/t))
  have hf : Measurable (Function.uncurry f) := by
    unfold f betaParameter Function.uncurry; fun_prop
  have ef (x : ℝ) : ENNReal.ofReal (betaParameter x) *
      (∫⁻ t in Ioi (0:ℝ), W t * ENNReal.ofReal (exp (-(t*(m^2+betaParameter x*X)))/t)) =
      ∫⁻ t in Ioi (0:ℝ), f x t := (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  unfold heatPhoton
  simp_rw [ef]
  rw [lintegral_lintegral_swap hf.aemeasurable]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0<t := ht
  have hp : IntegrableOn (heatProfile (X*t)) (Ioc 0 1) := by
    have hc : Continuous (heatProfile (X*t)) := by unfold heatProfile betaParameter; fun_prop
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : 0≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] heatProfile (X*t) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hx => mul_nonneg (beta_bounds hx).1 (exp_pos _).le
  rw [heatH, ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hp hn,
    ←mul_assoc,←lintegral_const_mul _ (by unfold heatProfile betaParameter; fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  unfold f heatProfile
  rw [mul_assoc,mul_left_comm (ENNReal.ofReal (betaParameter x)) (W t),
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (beta_bounds hx).1]
  have hh : -(t*(m^2+betaParameter x*X)) = -(m^2*t) + -(X*t)*betaParameter x := by ring
  rw [hh,exp_add]
  congr 2
  ring

end UV.MeasuredFinish
