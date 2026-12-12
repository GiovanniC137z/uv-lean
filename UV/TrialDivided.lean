import UV.TrialVariations
import UV.JordanResidueAnalytic

/-! Two resolvents on one enclosing circle. The formula also holds
when the two modes have the same invariant, with the actual derivative
in the divided difference. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology
namespace UV.SectorPlane.Trial

variable {c u v : ℂ} {r : ℝ} {f : ℂ → ℂ}

theorem sep (hu : u ∈ ball c r) {z : ℂ} (hz : z ∈ sphere c r) : z - u ≠ 0 := by
  rintro h
  rw [sub_eq_zero.mp h] at hz
  exact (ne_of_lt (show dist u c < r from hu)) hz

theorem kernel_cont (hu : u ∈ ball c r) :
    ContinuousOn (fun z => (z-u)⁻¹) (sphere c r) :=
  (continuousOn_id.sub continuousOn_const).inv₀ (fun _ hz => sep hu hz)

theorem kernel_product_zero (hu : u ∈ ball c r) (hv : v ∈ ball c r) :
    (∮ z in C(c,r), (z-u)⁻¹*(z-v)⁻¹) = 0 := by
  have hr : 0 ≤ r := dist_nonneg.trans (le_of_lt hu)
  by_cases h : u = v
  · subst v
    simpa only [show (-2:ℤ) = -((2:ℕ):ℤ) by norm_num,zpow_neg,zpow_natCast,
      pow_two,mul_inv] using
      (circleIntegral.integral_sub_zpow_of_ne (n := -2) (by decide) c u r)
  have he : EqOn (fun z => (z-u)⁻¹*(z-v)⁻¹)
      (fun z => (u-v)⁻¹ • ((z-u)⁻¹-(z-v)⁻¹)) (sphere c r) := by
    intro z hz
    have h₁ := sep hu hz
    have h₂ := sep hv hz
    have h₃ := sub_ne_zero.mpr h
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [circleIntegral.integral_congr hr he,circleIntegral.integral_smul,
    circleIntegral.integral_sub ((kernel_cont hu).circleIntegrable hr)
      ((kernel_cont hv).circleIntegrable hr),circleIntegral.integral_sub_inv_of_mem_ball hu,
      circleIntegral.integral_sub_inv_of_mem_ball hv,sub_self,smul_zero]

theorem cauchy (hu : u ∈ ball c r) (hf : AnalyticOnNhd ℂ f (closedBall c r)) :
    contour c r (fun z => (z-u)⁻¹ * f z) = f u :=
  (hf.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hu

theorem divided (hu : u ∈ ball c r) (hv : v ∈ ball c r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) :
    contour c r (fun z => f z * ((z-u)⁻¹*(z-v)⁻¹)) = dslope f u v := by
  have hr : 0 ≤ r := dist_nonneg.trans (le_of_lt hu)
  have hd := analyticOnNhd_dslope hf (ball_subset_closedBall hu)
  have he : EqOn (fun z => f z * ((z-u)⁻¹*(z-v)⁻¹))
      (fun z => (z-v)⁻¹ * dslope f u z + f u * ((z-u)⁻¹*(z-v)⁻¹)) (sphere c r) := by
    intro z hz
    have h := sep hu hz
    simp only [dslope_of_ne f (sub_ne_zero.mp h),slope_def_module,smul_eq_mul]
    ring
  have hi := ((kernel_cont hv).mul (hd.continuousOn.mono sphere_subset_closedBall)).circleIntegrable hr
  have hc : ContinuousOn (fun _ : ℂ => f u) (sphere c r) := continuousOn_const
  have hj := (hc.mul ((kernel_cont hu).mul (kernel_cont hv))).circleIntegrable hr
  rw [contour,circleIntegral.integral_congr hr he,circleIntegral.integral_add hi hj,
    circleIntegral.integral_const_mul,kernel_product_zero hu hv,mul_zero,add_zero]
  exact cauchy hv hd

end UV.SectorPlane.Trial
