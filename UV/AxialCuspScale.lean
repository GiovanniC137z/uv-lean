import UV.AxialCuspGamma

/-! The zero angular sector has a fractional power at the trivial holonomy with an exact Gamma coefficient. -/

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


def scale (d : ℝ) := 2 * |d| / 3
def test (d x : ℝ) := exp (-x) * (scale d+x)^(-2/3:ℝ)

theorem scaled_loss (hd : d≠0) :
    F 0-F d = (1/10) * scale d^(2/3:ℝ) * ∫ x in Ioi (0:ℝ), test d x := by
  have hp : 0 < scale d := by unfold scale;positivity
  have hh : 0 < 2 * |d| := by positivity
  have he (v : ℝ) (hv : 0<v) : drop d v*weight v =
      scale d^(2/3:ℝ)*test d (2 * |d| * v) := by
    unfold drop weight test
    rw [neg_mul,show 1+3*v=(scale d+2 * |d| *v)/scale d by
      field_simp;unfold scale;ring,Real.div_rpow (by positivity) hp.le,
      neg_div,Real.rpow_neg hp.le,div_inv_eq_mul]
    ring
  rw [loss,setIntegral_congr_fun measurableSet_Ioi (fun v hv => he v hv),
    integral_const_mul,integral_comp_mul_left_Ioi (test d) 0 hh,mul_zero,smul_eq_mul]
  field_simp
  ring

theorem scaled_gamma : Tendsto (fun d => ∫ x in Ioi (0:ℝ),test d x)
    (𝓝 0) (𝓝 (Gamma (1/3))) := by
  have hp : (0:ℝ)<1/3 := by norm_num
  rw [Gamma_eq_integral hp]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun d => ?_) (.of_forall fun d => ?_) (GammaIntegral_convergent hp) ?_
  · unfold test;fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 0<x at hx
    have hn : 0 ≤ scale d := by unfold scale;positivity
    rw [test,Real.norm_of_nonneg (by positivity),show (1/3-1:ℝ)=-2/3 by norm_num]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx
      (le_add_of_nonneg_left hn) (by norm_num)) (exp_pos _).le
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0<x at hx
  have hc : ContinuousAt (fun d => test d x) 0 := by
    unfold test
    exact continuousAt_const.mul (ContinuousAt.rpow_const (by unfold scale;fun_prop)
      (Or.inl (by simp [scale,hx.ne'])))
  rw [show (1/3-1:ℝ)=-2/3 by norm_num]
  simpa [test,scale] using hc.tendsto

end UV.AxialGreen
