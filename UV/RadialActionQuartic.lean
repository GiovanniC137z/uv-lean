import UV.RadialSourceAC

/-! Attainment in the exact source class, including integrability at
the tip. The second derivative is the derivative of the slope trace. -/
noncomputable section
open MeasureTheory Real Set
namespace UV.WeightedRadialCurvatureSource
open WeightedRadialCurvature

theorem quartic_acceleration (r : ℝ) :
    HasDerivAt (fun x : ℝ => 4*x^3) (12*r^2) r := by
  refine (((hasDerivAt_id' r).pow 3).const_mul 4).congr_deriv ?_
  norm_num
  ring

theorem quartic_density (r : ℝ) (hr : r ≠ 0) :
    (deriv (fun x : ℝ => 4*x^3) r)^2/r^4 = 144 := by
  rw [(quartic_acceleration r).deriv]
  field_simp
  norm_num

theorem quartic_profile :
    SourceFiniteCurvatureProfile (fun r => r^4) (fun r => 4*r^3) := by
  refine ⟨by fun_prop,by fun_prop,fun r _ => ?_,by norm_num,by norm_num,
    by norm_num,fun r hr => pow_pos hr.1 _,fun a b _ ha _ => ?_,?_⟩
  · simpa using (hasDerivAt_id' r).pow 4
  · exact smooth_ac ha (g:=fun r => 12*r^2) (by fun_prop) (fun r _ => quartic_acceleration r)
  have h : (fun r : ℝ => (deriv (fun x => 4*x^3) r)^2/r^4) =ᵐ[volume.restrict (Icc 0 1)]
      (fun _ => (144:ℝ)) := by
    filter_upwards [ae_restrict_of_ae (show ∀ᵐ x : ℝ ∂volume,x ≠ 0 by simp [ae_iff])] with r hr
    exact quartic_density r hr
  exact (integrable_const (μ:=volume.restrict (Icc (0:ℝ) 1)) (144:ℝ)).congr h.symm

theorem quartic_attains :
    curvatureAction (fun r => r^4) (deriv (fun r => 4*r^3)) 1 = 144 := by
  unfold curvatureAction
  rw [integral_Icc_eq_integral_Ioc]
  have h : EqOn (fun r : ℝ => (deriv (fun x => 4*x^3) r)^2/r^4)
      (fun _ => (144:ℝ)) (Ioc 0 1) := fun r hr => quartic_density r hr.1.ne'
  rw [setIntegral_congr_fun measurableSet_Ioc h,setIntegral_const]
  simp

end UV.WeightedRadialCurvatureSource
