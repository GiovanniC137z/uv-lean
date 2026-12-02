import UV.CliffordContact
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! The literal invariant derivative, regular origin, and ray equivalence
of the normalized massive kernel. -/

noncomputable section
open Filter Set Real
open scoped Topology

namespace UV

theorem inverseKernel_invariant_hasDerivAt (a M : ℝ) {u : ℝ}
    (hu : u + M ^ 2 ≠ 0) :
    HasDerivAt (fun v : ℝ => (kernel a M v)⁻¹)
      (a / (2 * Real.sqrt (u + M ^ 2)) * (kernel a M u)⁻¹) u := by
  have h := (((((hasDerivAt_id u).add_const (M ^ 2)).sqrt hu).sub_const M).const_mul a).exp
  simp_rw [inverse_kernel_eq_exp]
  convert h using 1
  simp only [depthProfile, one_div, id_eq]
  ring

theorem inverseKernel_invariant_derivative (a : ℝ) {M u : ℝ}
    (hM : 0 < M) (hu : 0 ≤ u) :
    deriv (fun v : ℝ => (kernel a M v)⁻¹) u =
      a / (2 * Real.sqrt (u + M ^ 2)) * (kernel a M u)⁻¹ :=
  (inverseKernel_invariant_hasDerivAt a M (by positivity)).deriv

/-- The actual divided difference, extended by its derivative, is regular
at the origin for positive kernel mass. -/
theorem inverseKernel_origin_divided_difference (a : ℝ) {M : ℝ} (hM : 0 < M) :
    ContinuousAt (Function.update (fun u : ℝ => ((kernel a M u)⁻¹ - 1) / u)
      0 (a / (2 * M))) 0 := by
  have hd := inverseKernel_invariant_hasDerivAt a M
    (u := 0) (by positivity)
  simpa only [zero_add, Real.sqrt_sq hM.le, kernel_zero hM.le, inv_one,
    mul_one, sub_zero] using hd.continuousAt_div

theorem massive_root_minus_radius_tendsto_zero (M : ℝ) :
    Tendsto (fun R : ℝ => Real.sqrt (R ^ 2 + M ^ 2) - R) atTop (𝓝 0) := by
  have hden : Tendsto (fun R : ℝ => Real.sqrt (R ^ 2 + M ^ 2) + R) atTop atTop :=
    tendsto_atTop_mono (fun R => by
      change R ≤ Real.sqrt (R ^ 2 + M ^ 2) + R
      linarith [Real.sqrt_nonneg (R ^ 2 + M ^ 2)]) tendsto_id
  have hh : Tendsto (fun R : ℝ => M ^ 2 /
      (Real.sqrt (R ^ 2 + M ^ 2) + R)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hden
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hs := Real.sq_sqrt (show 0 ≤ R ^ 2 + M ^ 2 by positivity)
  have hn : Real.sqrt (R ^ 2 + M ^ 2) + R ≠ 0 := by positivity
  apply (div_eq_iff hn).mpr
  nlinarith

theorem inverseKernel_ray_ratio_tendsto_one (a M : ℝ) :
    Tendsto (fun R : ℝ => (kernel a M (R ^ 2))⁻¹ / Real.exp (a * (R - M)))
      atTop (𝓝 1) := by
  have he := (Real.continuous_exp.tendsto (0 : ℝ)).comp
    (by simpa only [mul_zero] using (massive_root_minus_radius_tendsto_zero M).const_mul a)
  simp only [Real.exp_zero] at he
  convert he using 1
  funext R
  rw [inverse_kernel_eq_exp, ← Real.exp_sub]
  congr 1
  unfold depthProfile
  ring

theorem inverseKernel_ray_equivalence (a M : ℝ) :
    Asymptotics.IsEquivalent atTop (fun R : ℝ => (kernel a M (R ^ 2))⁻¹)
      (fun R => Real.exp (a * (R - M))) := by
  apply (Asymptotics.isEquivalent_iff_tendsto_one
    (Eventually.of_forall fun R => (Real.exp_pos _).ne')).mpr
  exact inverseKernel_ray_ratio_tendsto_one a M

theorem kernel_tendsto_zero_invariant {a : ℝ} (ha : 0 < a) (M : ℝ) :
    Tendsto (kernel a M) atTop (𝓝 0) := by
  have hu : Tendsto (fun u : ℝ => u + M ^ 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hs : Tendsto (fun u : ℝ => Real.sqrt (u + M ^ 2)) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp hu
  have hd : Tendsto (depthProfile M) atTop atTop :=
    hs.atTop_add (tendsto_const_nhds (x := -M))
  have hn := tendsto_neg_atTop_atBot.comp (hd.const_mul_atTop ha)
  convert Real.tendsto_exp_atBot.comp hn using 1
  funext u
  simp only [Function.comp_def, kernel, neg_mul]

theorem softWardVertex_at_origin (a m : ℝ) {M : ℝ} (hM : 0 < M) (μ : Fin 4) :
    softWardVertex a M m 0 μ = Complex.I • euclideanGamma μ := by
  simp [softWardVertex, kernel_zero hM.le]

end UV
