import UV.ZeroCollarTheta
import UV.ZeroCollarRectangle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The normal multiplicity of the comparison integral. The factor one tenth is the integral of the quartic radius divided by two. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

open UV.ContinueNormalHolonomy

variable {s t : ℝ}

def radiusMass (t r : ℝ) := normalTheta (t/r^8) 0

theorem radius_sum (ht : 0<t) :
    HasSum (fun j => ∫ r,term t 0 j r ∂radialMeasure)
      (∫ r,radiusMass t r ∂radialMeasure) := by
  have h := hasSum_integral_of_summable_integral_norm (term_integrable ht 0) (term_sum ht 0)
  simp only [term_theta] at h
  exact h

theorem radius_integrable (ht : 0<t) : Integrable (radiusMass t) radialMeasure := by
  have h := radius_sum ht
  have hp : 1≤∫ r,radiusMass t r ∂radialMeasure := by
    have he : (∫ r,term t 0 0 r ∂radialMeasure)=1 := by simp [term,model,radialMeasure]
    rw [←he,←h.tsum_eq]
    exact h.summable.le_tsum 0 fun _ _ => integral_nonneg fun _ => exp_nonneg _
  by_contra hn
  rw [integral_undef hn] at hp
  norm_num at hp

theorem radius_identity (ht : 0<t) :
    angular (fun x => proxy x t) 0=free t*∫ r,radiusMass t r ∂radialMeasure := by
  rw [←(radius_sum ht).tsum_eq]
  simp only [angular,sample,proxy,intervalIntegral.integral_of_le zero_le_one,tsum_mul_left]
  rfl

theorem area_value : (∫ r : ℝ,√π*r^4 ∂radialMeasure)=√π/5 := by
  rw [integral_const_mul]
  change √π*(∫ r in Ioc (0:ℝ) 1,r^4)=_
  rw [←intervalIntegral.integral_of_le zero_le_one,integral_pow]
  norm_num
  ring

theorem area_bound (hs : 0<s) :
    |s^4*(∫ r,radiusMass (s^8) r ∂radialMeasure)-√π/5| ≤ s^4 := by
  have hm : Integrable (fun r : ℝ => √π*r^4) radialMeasure := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    exact (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
  rw [←area_value,←integral_const_mul,←integral_sub
    ((radius_integrable (by positivity : 0<s^8)).const_mul _) hm,←Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C:=s^4) ?_).trans_eq
  · simp [radialMeasure]
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc
    (a:=(0:ℝ)) (b:=1))] with r hr
  exact (Real.norm_eq_abs _).trans_le (theta_cell hs hr.1)

theorem model_multiplicity (hs : 0<s) :
    |s^8*angular (fun x => proxy x (s^8)) 0-1/10| ≤ s^4 := by
  have he : constant*(√π/5)=1/10 := by
    rw [constant,Real.sqrt_mul (by norm_num),show √(4:ℝ)=2 by norm_num]
    have hp := Real.sqrt_pos.2 Real.pi_pos
    field_simp
    <;> ring
  rw [radius_identity (by positivity),free_scale hs,←he,
    show ∀ z : ℝ,s^8*(constant/s^4*z)=constant*(s^4*z) by intro z;field_simp,
    ←mul_sub,abs_mul,abs_of_pos constant_pos]
  exact (mul_le_of_le_one_left (abs_nonneg _) constant_bound).trans (area_bound hs)

end UV.QuarticTrace