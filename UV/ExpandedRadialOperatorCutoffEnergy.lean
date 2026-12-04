import UV.ExpandedRadialOperatorCutoff
import UV.ExpandedRadialOperatorRegularity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Convergence of the actual singular Dirichlet energies of smooth
cutoffs. Endpoint linear vanishing provides a scale-independent bound
for the derivative error, allowing dominated convergence. -/

noncomputable section

open Real Set Filter MeasureTheory
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ContDiff Topology

namespace UV.ExpandedRadialOperator

private instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure, Real.volume_Ioc]⟩

theorem cutoff_l2_tendsto (u : ℝ → ℝ) (hu : Continuous u) :
    Tendsto (fun t : ℝ => regularRadial (fun r => radialCutoff t r * u r)
      ((radialCutoff_smooth t).continuous.mul hu)) atTop (𝓝 (regularRadial u hu)) := by
  let v (t : ℝ) := regularRadial (fun r => radialCutoff t r * u r)
    ((radialCutoff_smooth t).continuous.mul hu)
  have hmem : ∀ᵐ r ∂radialMeasure, r ∈ Ioo (0 : ℝ) 1 := by
    rw [radial_measure_eq_open]
    exact ae_restrict_mem measurableSet_Ioo
  have hsq (t : ℝ) : ‖v t - regularRadial u hu‖^2 =
      ∫ r, (radialCutoff t r * u r-u r)^2 ∂radialMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (v t) (regularRadial u hu),
      regularRadial_coe (fun r => radialCutoff t r * u r) ((radialCutoff_smooth t).continuous.mul hu),
      regularRadial_coe u hu] with r hr hv hU
    change (v t - regularRadial u hu) r * (v t - regularRadial u hu) r = _
    have hvt : v t r = radialCutoff t r * u r := hv
    simp only [hr, Pi.sub_apply, hvt, hU, pow_two]
  have hlim : Tendsto (fun t : ℝ => ∫ r, (radialCutoff t r*u r-u r)^2 ∂radialMeasure)
      atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂radialMeasure)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun r => u r^2)
    · exact Filter.Eventually.of_forall (fun t =>
        ((((radialCutoff_smooth t).continuous.mul hu).sub hu).pow 2).aestronglyMeasurable)
    · filter_upwards with t
      filter_upwards with r
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := radialCutoff_nonneg t r
      have h2 := radialCutoff_le_one t r
      calc
        _ = (radialCutoff t r-1)^2 * u r^2 := by ring
        _ ≤ 1 * u r^2 := mul_le_mul_of_nonneg_right
          (by nlinarith [mul_nonneg h1 (sub_nonneg.mpr h2)]) (sq_nonneg _)
        _ = _ := one_mul _
    · exact (hu.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · filter_upwards [hmem] with r hr
      apply tendsto_const_nhds.congr'
      filter_upwards [radialCutoff_eventually_one hr] with t ht
      simp [ht]
  have hn : Tendsto (fun t : ℝ => ‖v t - regularRadial u hu‖^2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hsq, integral_zero] using hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hn
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using h

theorem cutoff_energy_tendsto (c : ℝ) (u g : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ContDiffOn ℝ ∞ u (Ioo 0 1))
    (hdu : ∀ r ∈ Ioo 0 1, HasDerivAt u (g r) r)
    (hg : ∀ r ∈ Ioo 0 1, |g r| ≤ M)
    (hleft : ∀ r ∈ Ioo 0 1, |u r| ≤ M*r)
    (hright : ∀ r ∈ Ioo 0 1, |u r| ≤ M*(1-r))
    (hV : Integrable (fun r => potential (3*c) r * u r ^ 2) radialMeasure) :
    Tendsto (fun t : ℝ => radialEnergy c (fun r => radialCutoff t r * u r))
      atTop (𝓝 (radialEnergy c u)) := by
  obtain ⟨C, hC, hD⟩ := transition_deriv_bounded
  let K := 4*M*C+M
  have hmem : ∀ᵐ r ∂radialMeasure, r ∈ Ioo (0 : ℝ) 1 := by
    rw [radial_measure_eq_open]
    exact ae_restrict_mem measurableSet_Ioo
  have hder (t r : ℝ) (hr : r ∈ Ioo 0 1) :
      deriv (fun x => radialCutoff t x * u x) r =
        deriv (radialCutoff t) r * u r + radialCutoff t r * g r :=
    (((radialCutoff_smooth t).differentiable (by simp)).differentiableAt.hasDerivAt.mul
      (hdu r hr)).deriv
  have hdb (t : ℝ) (ht : 0 ≤ t) (r : ℝ) (hr : r ∈ Ioo 0 1) :
      |deriv (fun x => radialCutoff t x * u x) r| ≤ K := by
    rw [hder t r hr]
    have h1 := radialCutoff_deriv_mul_bound ht hM hC hD (hleft r hr) (hright r hr)
    have h2 : |radialCutoff t r * g r| ≤ M := by
      rw [abs_mul, abs_of_nonneg (radialCutoff_nonneg t r)]
      exact (mul_le_mul_of_nonneg_left (hg r hr) (radialCutoff_nonneg t r)).trans
        (mul_le_of_le_one_left hM (radialCutoff_le_one t r))
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  unfold radialEnergy
  apply tendsto_integral_filter_of_dominated_convergence
    (fun r => K^2 + potential (3*c) r * u r ^ 2)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (test_energy_integrable c _
      (cutoff_smooth hu (radialCutoff_smooth t) (radialCutoff_tsupport ht))
      (tsupport_mul_subset_left.trans (radialCutoff_tsupport ht))).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    filter_upwards [hmem] with r hr
    have hP : 0 ≤ potential (3*c) r := by unfold potential; positivity
    have hVb : potential (3*c) r * (radialCutoff t r * u r)^2 ≤
        potential (3*c) r * u r^2 := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ hP
      exact (mul_le_mul_of_nonneg_right
        (pow_le_one₀ (radialCutoff_nonneg t r) (radialCutoff_le_one t r)) (sq_nonneg _)).trans_eq
          (one_mul _)
    rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hP (sq_nonneg _)))]
    apply add_le_add _ hVb
    rw [← sq_abs (deriv (fun x => radialCutoff t x * u x) r)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hdb t ht r hr) 2
  · exact (integrable_const _).add hV
  · filter_upwards [hmem] with r hr
    apply tendsto_const_nhds.congr'
    filter_upwards [radialCutoff_eventually_one hr, radialCutoff_deriv_eventually_zero hr]
      with t ht hdt
    simp only [hder t r hr, ht, hdt, zero_mul, one_mul, zero_add, (hdu r hr).deriv]

end UV.ExpandedRadialOperator
