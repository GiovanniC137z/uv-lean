import UV.NeutralParabolic
import UV.NeutralBesselBounds

/-! Rescale the approximate identity around an interior source.
Keep the fixed Gaussian integral as its mass. -/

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

def mass := √(π/(1/4))
def bell (v : ℝ) := exp (-(1/4)*v^2)
def point (y t v : ℝ) := y+√t*v

theorem mass_pos : 0<mass := by unfold mass;positivity

theorem scale_integral (f : ℝ → ℝ) (y : ℝ) {t : ℝ} (ht : 0<t) :
    (∫ x,f x*P t x y ∂μ) =
      ∫ v, (Ioc (0:ℝ) 1).indicator (fun x => f x*B (z t x y)) (point y t v)*bell v := by
  let h := (Ioc (0:ℝ) 1).indicator (fun x => f x*P t x y)
  have hs := sqrt_pos.mpr ht
  have hh := Measure.integral_comp_mul_left (fun q => h (y+q)) (√t)
  rw [integral_add_left_eq_self,abs_of_pos (inv_pos.mpr hs),smul_eq_mul] at hh
  rw [radialMeasure,←integral_indicator measurableSet_Ioc]
  apply Eq.trans _ (show (∫ v,√t*h (point y t v)) = _ from ?_)
  · rw [integral_const_mul]
    unfold point
    rw [hh,mul_inv_cancel_left₀ hs.ne']
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : point y t v∈J
  · have hg : G t (point y t v) y = bell v / √t := by
      rw [G,point,add_sub_cancel_left,mul_pow,sq_sqrt ht.le,bell]
      congr 2
      field_simp
    unfold h
    rw [indicator_of_mem hv,indicator_of_mem hv,P,hg]
    field_simp
  simp only [h,indicator_of_notMem hv,mul_zero,zero_mul]

theorem shifted_limit (y v : ℝ) :
    Tendsto (fun t => point y t v) (𝓝[>] 0) (𝓝 y) := by
  have h : Continuous (fun t => point y t v) := by unfold point;fun_prop
  simpa [point] using h.continuousAt.tendsto.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)

theorem B_scaled {y : ℝ} (hy : 0<y) (v : ℝ) :
    Tendsto (fun t => B (z t (point y t v) y)) (𝓝[>] 0) (𝓝 1) := by
  have hi := ((shifted_limit y v).mul_const y).div_const 2
  have hx : Tendsto (fun t => z t (point y t v) y) (𝓝[>] 0) atTop := by
    simpa only [z,div_eq_mul_inv,mul_inv,mul_assoc] using
      (Tendsto.pos_mul_atTop (show (0:ℝ)<y*y/2 by positivity) hi tendsto_inv_nhdsGT_zero)
  exact B_one.comp hx

end UV.NeutralGaussian
