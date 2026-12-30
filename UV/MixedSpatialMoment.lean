import UV.MixedSurvivalEnvelope

/-! Extract the quadratic endpoint factor with one exponential left over.
The estimate uses the second moment of displacement and the wall r ≤ 1. -/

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

theorem tiny_survival {s : ℝ} (hs : 0<s) (hx : x∈J) (hu : u ≤ 2*s) (h : x^4≤2*u) :
    survival (data b) s x ≤ 6144*x^4*env u x := by
  apply (survival_env_one b hs hx hu).trans
  rw [sq]
  exact mul_le_mul_of_nonneg_right (env_small_tip hx h) (env_pos _ _).le

def rowMoment (u x : ℝ) := ∫ y,(data b).heatKernel u x y*y^2 ∂μ

theorem norm_row_le (hu : 0<u) (hx : x∈J) :
    rowMoment b u x ≤ survival (data b) u x := by
  have h := row_cont (data b) hu x
  apply integral_mono_ae (interval_int (h.mul (continuous_id'.pow 2))) (interval_int h)
  filter_upwards [ae_restrict_mem (s:=J) measurableSet_Ioc] with y hy
  exact mul_le_of_le_one_right ((data b).heatKernel_nonnegative hu x hx y hy)
    (pow_le_one₀ hy.1.le hy.2)

theorem norm_row_displacement (hu : 0<u) (hx : x∈J) :
    rowMoment b u x ≤ survival (data b) u x * (2*x^2) + 4*u := by
  let K := (data b).heatKernel u x
  have h := row_cont (data b) hu x
  have h1 := (interval_int h).mul_const (2*x^2)
  have h2 : Integrable (fun y => 2*(K y*(y-x)^2)) μ :=
    (interval_int (h.mul ((continuous_id'.sub continuous_const).pow 2))).const_mul _
  calc
    _ ≤ ∫ y,K y*(2*x^2)+2*(K y*(y-x)^2) ∂μ := by
      apply integral_mono_ae (interval_int (h.mul (continuous_id'.pow 2))) (h1.add h2)
      filter_upwards [ae_restrict_mem (s:=J) measurableSet_Ioc] with y hy
      have hk : 0≤K y := (data b).heatKernel_nonnegative hu x hx y hy
      change K y*y^2 ≤ K y*(2*x^2)+2*(K y*(y-x)^2)
      nlinarith only [mul_nonneg hk (sq_nonneg (y-2*x))]
    _ ≤ _ := by
      rw [integral_add h1 h2,integral_const_mul,integral_mul_const]
      apply add_le_add le_rfl
      linarith only [show (∫ y,K y*(y-x)^2 ∂μ) ≤ 2*u from second_moment b hu hx]

theorem norm_row_env (hu : 0<u) (hx : x∈J) :
    rowMoment b u x ≤ 6144*x^2*env u x := by
  have hh : u≤2*u := by linarith
  have h0 := env_pos u x
  by_cases h : x^4≤2*u
  · exact (norm_row_le b hu hx).trans ((tiny_survival b hu hx hh h).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hx.1.le hx.2 (by decide)) (by norm_num)) h0.le))
  rcases le_total (env u x) (x^2) with he|he
  · refine (norm_row_le b hu hx).trans ((survival_env_one b hu hx hh).trans ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg x]) h0.le
  apply (norm_row_displacement b hu hx).trans
  nlinarith only [mul_le_mul_of_nonneg_left (survival_env_lin b hu hx hh) (sq_nonneg x),
    mul_le_mul_of_nonneg_left he (sq_nonneg x),not_le.mp h,hu]

end UV.MixedReturn
