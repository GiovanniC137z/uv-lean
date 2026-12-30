import UV.NeutralGaussianScale

/-! Limit of the free profile on every interior evaluation against an
arbitrary continuous bounded test function. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.NeutralGaussian

open UV.CollarEigenmode UV.ExpandedNormalWord UV.ExpandedRadialOperator
open UV.ExpandedSpectralHeat UV.ExpandedBoundedRadialKernel
open UV.ExpandedNeutralRadial UV.ExpandedPositiveHeatGreen UV.ChargedSurvival
open UV.ContinueCollarHSIdentity (radialMeasure)
local notation "μ" => radialMeasure
local notation "I" => Icc (0:ℝ) 1
local notation "J" => Ioc (0:ℝ) 1

def localized (f : ℝ → ℝ) (y t v : ℝ) :=
  (Ioc (0:ℝ) 1).indicator (fun x => f x*B (z t x y)) (point y t v)*bell v

theorem localized_cont {f : ℝ → ℝ} (hf : Continuous f) (y t : ℝ) :
    Measurable (localized f y t) := by
  have hb : Continuous (fun x => B (z t x y)) :=
    B_cont.comp (f:=fun x => z t x y) (by unfold z;fun_prop)
  have hp : Continuous (point y t) := by unfold point;fun_prop
  have hg : Continuous bell := by unfold bell;fun_prop
  exact (((hf.mul hb).measurable.indicator measurableSet_Ioc).comp hp.measurable).mul hg.measurable

theorem localized_bound {f : ℝ → ℝ} {M : ℝ} (hm : 0≤M) (hf : ∀ x, ‖f x‖≤M)
    {t y : ℝ} (ht : 0<t) (hy : 0<y) (v : ℝ) : ‖localized f y t v‖ ≤ M*2*bell v := by
  have hg : 0<bell v := exp_pos _
  rw [localized,norm_mul,Real.norm_of_nonneg hg.le]
  apply mul_le_mul_of_nonneg_right _ hg.le
  by_cases h : point y t v∈J
  · rw [indicator_of_mem h,norm_mul]
    obtain ⟨h₁,h₂⟩ := B_bounds (z_pos ht h.1 hy)
    have h0 := (mul_nonneg base_pos.le (le_min zero_le_one (sq_nonneg _))).trans h₁
    rw [Real.norm_of_nonneg h0]
    exact mul_le_mul (hf _) (h₂.trans (mul_le_of_le_one_right (by norm_num) (min_le_left _ _))) h0 hm
  rw [indicator_of_notMem h,norm_zero]
  positivity

theorem localized_tendsto {f : ℝ → ℝ} (hf : Continuous f) {y : ℝ}
    (hy : y∈Ioo 0 1) (v : ℝ) :
    Tendsto (fun t => localized f y t v) (𝓝[>] 0) (𝓝 (f y * bell v)) := by
  have hp := shifted_limit y v
  have ht := (((hf.tendsto y).comp hp).mul (B_scaled hy.1 v)).mul_const (bell v)
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards [hp.eventually (Ioo_mem_nhds hy.1 hy.2)] with t ht
  rw [localized,indicator_of_mem (Ioo_subset_Ioc_self ht)]
  rfl

theorem approximate {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hm : 0≤M) (hM : ∀ x, ‖f x‖≤M)
    {y : ℝ} (hy : y∈Ioo 0 1) :
    Tendsto (fun t => ∫ x,f x*P t x y ∂μ) (𝓝[>] 0) (𝓝 (mass * f y)) := by
  have hb : Integrable bell :=
    integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)
  have h := tendsto_integral_filter_of_dominated_convergence
    (F:=localized f y) (f:=fun v => f y*bell v) (l:=𝓝[>] 0)
    (fun v => M*2*bell v)
    (.of_forall fun t => (localized_cont hf y t).aestronglyMeasurable)
    (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact .of_forall (localized_bound hm hM (show 0<t from ht) hy.1)) (hb.const_mul _)
    (.of_forall (localized_tendsto hf hy))
  have hbell : (∫ x,bell x) = mass := integral_gaussian _
  rw [integral_const_mul,hbell,mul_comm] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (scale_integral f y (show 0<t from ht)).symm

end UV.NeutralGaussian
