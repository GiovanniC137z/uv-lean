import UV.MixedSpatialMoment

/-! A uniform neutral row bound and neutral and charged kernel
comparisons against the combined duration. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.MixedReturn

open UV.CollarEigenmode UV.ExpandedNormalWord UV.ExpandedRadialOperator
open UV.ExpandedSpectralHeat UV.ExpandedBoundedRadialKernel
open UV.ExpandedNeutralRadial UV.ExpandedPositiveHeatGreen UV.ChargedSurvival
open UV.ContinueCollarHSIdentity (radialMeasure)
local notation "μ" => radialMeasure
local notation "I" => Icc (0:ℝ) 1
local notation "J" => Ioc (0:ℝ) 1

open UV.ChargedBridge UV.NeutralGaussian
variable {j : AngularCharge} (b : ChargedBasis j) {u v x : ℝ}

theorem neutral_integral (S : NormalWordSpectra) (hv : 0<v) (hx : x∈J) :
    (∫ y, S.neutralData.heatKernel v y x ∂μ) ≤ 2 := by
  have hi : Integrable (fun y => P v y x) μ := interval_int (P_cont v x)
  have hm := mass_pos
  apply le_of_mul_le_mul_left _ hm
  rw [←integral_const_mul]
  calc
    _ ≤ ∫ y,P v y x ∂μ := by
      refine integral_mono_of_nonneg ?_ hi ?_
      · filter_upwards [ae_restrict_mem (s:=J) measurableSet_Ioc] with y hy
        exact mul_nonneg hm.le (S.neutralData.heatKernel_nonnegative hv y hy x hx)
      filter_upwards [ae_restrict_mem (s:=J) measurableSet_Ioc] with y hy
      exact upper_closed S.neutral.basis S.neutral.eigenvalue S.neutral.eigenvector hv hy hx
    _ = ∫ y,localized (fun _ => 1) x v y := by
      simpa only [one_mul,localized] using scale_integral (fun _ => 1) x hv
    _ ≤ ∫ y,1*2*bell y := by
      apply integral_mono_of_nonneg
      · filter_upwards with y
        rw [localized]
        have hh : 0<bell y := exp_pos _
        apply mul_nonneg _ hh.le
        by_cases h : point x v y∈J
        · rw [indicator_of_mem h,one_mul]
          exact (mul_nonneg base_pos.le (le_min zero_le_one (sq_nonneg _))).trans
            (B_bounds (z_pos hv h.1 hx.1)).1
        rw [indicator_of_notMem h]
      · exact (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)).const_mul _
      exact .of_forall fun y => (le_abs_self _).trans (localized_bound zero_le_one
        (f:=fun (_ : ℝ) => (1:ℝ)) (fun _ => by simp) hv hx.1 y)
    _ = mass * 2 := by
      rw [integral_const_mul,one_mul,show (∫ y,bell y) = mass from integral_gaussian _,mul_comm]

theorem point_large_time (hu : 0<u) (hv : 0<v) (hle : u≤v) :
    √(u+v)≤2*√v := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [sq_sqrt (by positivity),mul_pow,sq_sqrt hv.le]
  linarith

theorem neutral_point (S : NormalWordSpectra) (hu : 0<u) (hv : 0<v) (hle : u≤v)
    (hx : x∈J) {y : ℝ} (hy : y∈J) :
    S.neutralData.heatKernel v y x ≤ 2*upper/√(u+v)*tag v y x := by
  have h := neutral_gaussian_upper S hv hy hx
  rw [neutral_eq] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (tag_nonneg _ _ _)
  have h1 : exp (-(y-x)^2/(4*v))≤1 := exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  rw [G]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (sqrt_nonneg v)) upper_pos.le).trans ?_
  have hp := upper_pos
  field_simp
  linarith [point_large_time hu hv hle]

theorem charged_point (hu : 0<u) (hv : 0<v) (hle : v≤u) (hx : x∈J)
    {y : ℝ} (hy : y∈J) :
    (data b).heatKernel u x y ≤ 8/√(u+v)*survival (data b) (u/2) x := by
  have h := half_pos hu
  let d := data b
  have he : (data b).heatKernel u x y =
      ∫ z,d.heatKernel (u/2) x z * d.heatKernel (u/2) z y ∂μ := by
    simpa only [add_halves] using compose d h h x y
  rw [he,survival,←integral_const_mul]
  refine integral_mono_of_nonneg ?_ ((interval_int (row_cont d h x)).const_mul _) ?_
  · filter_upwards [ae_restrict_mem (s:=J) measurableSet_Ioc] with z hz
    exact mul_nonneg (d.heatKernel_nonnegative h x hx z hz) (d.heatKernel_nonnegative h z hz y hy)
  filter_upwards [ae_restrict_mem (s:=J) measurableSet_Ioc] with z hz
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (d.heatKernel_nonnegative h x hx z hz)
  apply (uniform_kernel b h hz hy).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,sq_sqrt h.le,sq_sqrt (by positivity)]
  linarith

end UV.MixedReturn
