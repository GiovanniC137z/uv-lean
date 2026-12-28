import UV.ZeroCollarTheta
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The model rescaling is exact at positive duration. The integral on the half line is identified with the positive Gamma series by the winding calculation. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

open UV.ContinueNormalHolonomy

def limitDensity (a r : ℝ) := constant*relativeNormalTheta (r^8)⁻¹ a

variable {s a : ℝ}

theorem rescale_loss (hs : 0<s) (a : ℝ) :
    s^3*loss (fun x => proxy x (s^8)) a =
      ∫ r in (0:ℝ)..s⁻¹,limitDensity a r := by
  have ht : 0<s^8 := by positivity
  have he : (∫ r in (0:ℝ)..1,relativeNormalTheta (s^8/r^8) a) =
      s*(∫ r in (0:ℝ)..s⁻¹,relativeNormalTheta (r^8)⁻¹ a) := by
    have h := intervalIntegral.smul_integral_comp_mul_left
      (fun r => relativeNormalTheta (s^8/r^8) a) (a:=(0:ℝ)) (b:=s⁻¹) s
    rw [smul_eq_mul,mul_zero,mul_inv_cancel₀ hs.ne'] at h
    refine h.symm.trans (congrArg (s * ·) ?_)
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    rw [mul_pow,div_mul_eq_div_div,div_self ht.ne',one_div]
  rw [proxy_loss ht,free_scale hs,he]
  unfold limitDensity
  rw [intervalIntegral.integral_const_mul]
  field_simp

theorem limit_density_integrable (ha : ∀ m : ℤ,a≠(m:ℝ)) :
    IntegrableOn (limitDensity a) (Ioi 0) := by
  by_contra h
  have h₀ : (∫ r in Ioi 0,limitDensity a r)=0 := integral_undef h
  exact (quarticHolonomyConstant_positive ha).ne'
    ((quarticHolonomyProfile_integral a).symm.trans h₀)

theorem proxy_limit (ha : ∀ m : ℤ,a≠(m:ℝ)) :
    Tendsto (fun s : ℝ => s^3*loss (fun x => proxy x (s^8)) a)
      (𝓝[>] 0) (𝓝 (quarticHolonomyConstant a)) := by
  have ht : Tendsto (fun s : ℝ => s⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have h := intervalIntegral_tendsto_integral_Ioi 0 (limit_density_integrable ha) ht
  have he : (∫ r in Ioi 0,limitDensity a r)=quarticHolonomyConstant a :=
    quarticHolonomyProfile_integral a
  rw [he] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (rescale_loss hs a).symm

end UV.QuarticTrace