import UV.NeutralOuterMass

/-! Return density at a single endpoint, with separate comparisons when the
neutral interval or the charged interval is the longer of the two. -/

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

def pair (S : NormalWordSpectra) (u v x y : ℝ) :=
  (data b).heatKernel u x y * S.neutralData.heatKernel v y x

def density (S : NormalWordSpectra) (u v x : ℝ) := ∫ y,pair b S u v x y ∂μ

theorem col_cont {ι : Type*} (d : RadialHeatData ι) (hu : 0<u) (x : ℝ) :
    Continuous (fun y => d.heatKernel u y x) :=
  (d.heatKernel_continuous hu).comp (f:=fun y => (y,x)) (continuous_id.prodMk continuous_const)

variable (S : NormalWordSpectra) (hu : 0<u) (hv : 0<v) (hx : x∈J)
include hu hv

theorem pair_int (x : ℝ) : Integrable (pair b S u v x) μ :=
  interval_int ((row_cont (data b) hu x).mul (col_cont S.neutralData hv x))

include hx

theorem pair_pos {y : ℝ} (hy : y∈J) : 0 ≤ pair b S u v x y :=
  mul_nonneg ((data b).heatKernel_nonnegative hu x hx y hy)
    (S.neutralData.heatKernel_nonnegative hv y hy x hx)

theorem row_u (hle : v≤u) :
    density b S u v x ≤ (8/√(u+v)*survival (data b) (u/2) x)*2 := by
  have hz : 0≤survival (data b) (u/2) x := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (s:=J) measurableSet_Ioc] with y hy
    exact (data b).heatKernel_nonnegative (half_pos hu) x hx y hy
  apply le_trans _ (mul_le_mul_of_nonneg_left (neutral_integral S hv hx) (by positivity))
  rw [←integral_const_mul]
  apply integral_mono_ae (pair_int b S hu hv x) ((interval_int (col_cont S.neutralData hv x)).const_mul _)
  filter_upwards [ae_restrict_mem (s:=J) measurableSet_Ioc] with y hy
  exact mul_le_mul_of_nonneg_right (charged_point b hu hv hle hx hy)
    (S.neutralData.heatKernel_nonnegative hv y hy x hx)

theorem row_v (hle : u≤v) :
    density b S u v x ≤ 2*upper/√(u+v)*survival (data b) u x := by
  rw [survival,←integral_const_mul]
  apply integral_mono_ae (pair_int b S hu hv x) ((interval_int (row_cont _ hu x)).const_mul _)
  filter_upwards [ae_restrict_mem (s:=J) measurableSet_Ioc] with y hy
  have hp := upper_pos
  rw [mul_comm (2*upper / _)]
  exact mul_le_mul_of_nonneg_left ((neutral_point S hu hv hle hx hy).trans
    (mul_le_of_le_one_right (by positivity) (min_le_left _ _)))
    ((data b).heatKernel_nonnegative hu x hx y hy)

theorem row_v_power (hle : u≤v) :
    density b S u v x ≤ (2*upper/√(u+v)*(4*x^2/(u+v)^2))*rowMoment b u x := by
  rw [rowMoment,←integral_const_mul]
  have h1 : Integrable (fun y => (data b).heatKernel u x y*y^2) μ :=
    interval_int ((row_cont _ hu x).mul (continuous_id'.pow 2))
  apply integral_mono_ae (pair_int b S hu hv x) (h1.const_mul _)
  filter_upwards [ae_restrict_mem (s:=J) measurableSet_Ioc] with y hy
  have hp := upper_pos
  have ht : tag v y x ≤ 4*x^2/(u+v)^2*y^2 := by
    apply le_trans (min_le_right _ _)
    rw [div_pow,mul_pow]
    have hy0 := hy.1
    have hx0 := hx.1
    field_simp
    nlinarith
  rw [pair,mul_left_comm (_ * _),←mul_assoc]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    ((neutral_point S hu hv hle hx hy).trans (mul_le_mul_of_nonneg_left ht (by positivity)))
    ((data b).heatKernel_nonnegative hu x hx y hy)

end UV.MixedReturn
