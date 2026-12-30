import UV.AxialGreenTail

/-! Exact one-dimensional Laplace representation for the diagonal trace, including b = 0. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialGreen

open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.RoughCurvature UV.QuarticTrace
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
local notation "μ" => radialMeasure
local notation "J" => Ioc (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩
variable {r s d b z w t v : ℝ}

def price (d v : ℝ) := drop d v*tail v

theorem tail_nn (hv : 0<v) : 0≤tail v := by unfold tail;positivity
theorem drop_pos (d v : ℝ) : 0<drop d v := exp_pos _
theorem price_nn (d : ℝ) (hv : 0<v) : 0≤price d v :=
  mul_nonneg (drop_pos d _).le (tail_nn hv)

theorem window_cap (d : ℝ) (hv : 0<v) :
    (∫⁻ r,window d r v ∂μ) = ENNReal.ofReal (1/5)*ENNReal.ofReal (price d v) := by
  have hm := (collarRadius_in_unit_interval hv).2.le
  have hp := drop_pos d v
  calc
    _ = ∫⁻ r, (Ioc 0 (collarRadius v)).indicator
        (fun r : ℝ => ENNReal.ofReal (drop d v)*ENNReal.ofReal (r^4)) r ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have he : v∈Ioc 0 (collarDepth r) ↔ r∈Ioc 0 (collarRadius v) :=
        and_congr (iff_of_true hv hr.1) (depth_test hr.1 hv)
      by_cases h : v∈Ioc 0 (collarDepth r)
      · rw [window,indicator_of_mem h,indicator_of_mem (he.mp h),mul_comm (r^4),ENNReal.ofReal_mul hp.le]
      rw [window,indicator_of_notMem h,indicator_of_notMem (mt he.mpr h)]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioc,radialMeasure,Measure.restrict_restrict_of_subset
        (Ioc_subset_Ioc le_rfl hm),lintegral_const_mul _ (by fun_prop),quartic_slice hv,
        ←ENNReal.ofReal_mul hp.le,←ENNReal.ofReal_mul (by positivity),price]
      congr 1
      ring

theorem window_meas (d : ℝ) : Measurable (Function.uncurry (window d)) := by
  change Measurable ({p : ℝ×ℝ | 0<p.2 ∧ p.2≤collarDepth p.1}.indicator
      (fun p => ENNReal.ofReal (p.1^4*drop d p.2)))
  unfold drop collarDepth
  exact Measurable.indicator (by fun_prop) ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (by fun_prop)))

theorem diagonal_price (d : ℝ) :
    bill d = ENNReal.ofReal (1/5)*∫⁻ v in Ioi (0:ℝ),ENNReal.ofReal (price d v) := by
  have hm : Measurable (price d) := by unfold price drop tail;fun_prop
  have he (v) : (∫⁻ r,window d r v ∂μ) =
      (Ioi (0:ℝ)).indicator (fun v => ENNReal.ofReal (1/5)*ENNReal.ofReal (price d v)) v := by
    by_cases hv : v∈Ioi (0:ℝ)
    · rw [indicator_of_mem hv,window_cap _ hv]
    rw [indicator_of_notMem hv]
    simp [window,show ∀ r,v∉Ioc 0 (collarDepth r) from fun _ h => hv h.1]
  have hh : bill d = ∫⁻ r, (∫⁻ v,window d r v) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact window_mass d hr
  rw [hh,lintegral_lintegral_swap (window_meas d).aemeasurable]
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Ioi,lintegral_const_mul _ hm.ennreal_ofReal]

theorem bill_finite (d : ℝ) : bill d < ⊤ := by
  have h : bill d ≤ ∫⁻ _r,(1:ℝ≥0∞) ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact ENNReal.ofReal_le_one.mpr (K_le d hr hr)
  exact h.trans_lt (by simp)

theorem price_int (d : ℝ) : IntegrableOn (price d) (Ioi 0) := by
  have hm : Measurable (price d) := by unfold price drop tail;fun_prop
  have h := bill_finite d
  rw [diagonal_price] at h
  exact (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hv => price_nn _ hv)).mp
      (ENNReal.lt_top_of_mul_ne_top_right h.ne (ENNReal.ofReal_pos.mpr (by norm_num)).ne').ne

end UV.AxialGreen
