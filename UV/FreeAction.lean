import UV.FreeCalibration

/-! Pass to the singular tip by a bounded nonnegative exhaustion. In particular both integrals in the identity exist. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.FreeSlope
open UV.FreeSlopeTip WeightedRadialCurvatureSource WeightedRadialCurvature AbsoluteContinuity

variable {C r t u : ℝ}

theorem pass_to_tip {F : ℝ → ℝ} (hi : IntegrableOn F (Icc (0:ℝ) 1)) :
    Tendsto (fun r => ∫ s in Icc r 1, F s) (𝓝[>] 0) (𝓝 (∫ s in Icc (0:ℝ) 1,F s)) := by
  have hu : IntegrableOn F (uIcc (0:ℝ) 1) := by rwa [uIcc_of_le zero_le_one]
  have ht := intervalIntegral.continuousOn_primitive_interval_left hu
  rw [uIcc_of_le zero_le_one] at ht
  have hi' : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 1] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (inside.mono fun _ hr => Ioc_subset_Icc_self hr))
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  refine ((ht 0 ⟨le_rfl,zero_le_one⟩).tendsto.mono_left hi').congr' ?_
  filter_upwards [inside] with r hr
  rw [intervalIntegral.integral_of_le hr.2,integral_Icc_eq_integral_Ioc]

variable {f p : ℝ → ℝ} (D : SourceFiniteCurvatureProfile f p) (H : normal C)
include D H

theorem charge_zero : Tendsto (charge C f p) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hf,hp⟩ := tip_zero D
  have hh := (((w_tip H).mul hp).add ((g_tip H).mul hf)).const_mul 2
  simp only [mul_zero,add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [inside] with r hr
  have h := hr.1
  unfold charge
  field_simp

theorem excess_limit : Tendsto (fun r => ∫ s in Icc r 1,excess C f p s) (𝓝[>] 0)
    (𝓝 (curvatureAction f (deriv p) 1-2*√C)) := by
  have hh := (pass_to_tip D.action_integrable).sub ((charge_zero D H).const_sub (2*√C))
  rw [sub_zero] at hh
  exact hh.congr' (inside.mono fun _ h => (local_square D H h).2.symm)

omit H in
theorem excess_nn (C : ℝ) (hr : r∈Ioc (0:ℝ) 1) : 0 ≤ excess C f p r :=
  div_nonneg (sq_nonneg _) (source_profile_positive D hr).le

theorem excess_int : IntegrableOn (excess C f p) (Icc (0:ℝ) 1) := by
  let a (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have ha (n : ℕ) : a n∈Ioc (0:ℝ) 1 :=
    ⟨by unfold a;positivity,one_div_le_one_div_of_le zero_lt_one (by simp) |>.trans_eq (by norm_num)⟩
  have ht : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun i => (ha i).1⟩
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
    (I:=curvatureAction f (deriv p) 1-2*√C+1) (a:=a)
    (fun n => (local_square D H (ha n)).1.mono_set Ioc_subset_Icc_self)
    tendsto_one_div_add_atTop_nhds_zero_nat ?_
  filter_upwards [((excess_limit D H).comp ht).eventually (gt_mem_nhds (lt_add_one _))] with n hn
  have he : EqOn (fun s => ‖excess C f p s‖) (excess C f p) (Ioc (a n) 1) :=
    fun _ hs => (Real.norm_eq_abs _).trans (abs_of_nonneg (excess_nn D C
      ⟨(ha n).1.trans hs.1,hs.2⟩))
  rw [setIntegral_congr_fun measurableSet_Ioc he,←integral_Icc_eq_integral_Ioc]
  exact le_of_lt hn

theorem free_action : curvatureAction f (deriv p) 1 =
    2*√C + ∫ r in Icc (0:ℝ) 1,excess C f p r := by
  rw [tendsto_nhds_unique (pass_to_tip (excess_int D H)) (excess_limit D H)]
  ring

theorem free_bound : 2*√C ≤ curvatureAction f (deriv p) 1 := by
  rw [free_action D H,integral_Icc_eq_integral_Ioc]
  refine le_add_of_nonneg_right (integral_nonneg_of_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact excess_nn D C hr

end UV.FreeSlope
