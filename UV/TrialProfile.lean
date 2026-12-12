import UV.CliffordWard
import UV.PrincipalSqrt
import UV.JointKernelDividedDifference

/-! The exact massive inverse kernel and a circle enclosing any finite
list of Euclidean invariants on the principal square-root branch. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Matrix.Norms.Operator RealInnerProductSpace
namespace UV.SectorPlane.Trial

def profile (a M : ℝ) (z : ℂ) :=
  Complex.exp ((a:ℂ) * (principalSqrt (z+(M:ℂ)^2) - M))

theorem analytic_profile (a M : ℝ) {z : ℂ} (hz : 0 < z.re + M^2) :
    AnalyticAt ℂ (profile a M) z := by
  have h : 0 < (z+(M:ℂ)^2).re := by simpa [pow_two] using hz
  have hs : AnalyticAt ℂ (fun w => principalSqrt (w+(M:ℂ)^2)) z :=
    (principalSqrt_analyticOnNhd_rightHalfPlane _ h).comp
      (f := fun w => w+(M:ℂ)^2) (analyticAt_id.add analyticAt_const)
  exact (analyticAt_const.mul (hs.sub analyticAt_const)).cexp

theorem profile_real (a M : ℝ) {u : ℝ} (hu : 0 ≤ u + M^2) :
    profile a M u = (kernel a M u : ℂ)⁻¹ := by
  rw [profile,←Complex.ofReal_pow,←Complex.ofReal_add,principalSqrt_ofReal hu,
    ←Complex.ofReal_inv,inverse_kernel_eq_exp,depthProfile]
  push_cast
  rfl

theorem profile_slope (a : ℝ) {M : ℝ} (hm : 0 < M) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    dslope (profile a M) (u:ℂ) (v:ℂ) =
      dslope (fun t : ℝ => ((kernel a M t:ℂ)⁻¹)) u v := by
  by_cases h : v = u
  · subst v
    rw [dslope_same,dslope_same]
    have hh := (analytic_profile a M (z := u) (by simp only [Complex.ofReal_re]; positivity)).differentiableAt.hasDerivAt.comp_ofReal
    exact (hh.congr_of_eventuallyEq (f₁ := fun t : ℝ => ((kernel a M t:ℂ)⁻¹)) (by
      filter_upwards [Ioi_mem_nhds (show -M^2 < u by nlinarith)] with t ht
      exact (profile_real a M (u := t) (by change -M^2 < t at ht; linarith)).symm)).deriv.symm
  rw [dslope_of_ne _ (Complex.ofReal_injective.ne h),dslope_of_ne _ h]
  simp [slope,profile_real a M (u := u) (by positivity),profile_real a M (u := v) (by positivity),
    Complex.real_smul]

theorem spectral_circle {ι : Type*} [Fintype ι] (p : ι → DiracMomentum) (a : ℝ)
    {M : ℝ} (hm : 0 < M) :
    ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ (∀ i, ((‖p i‖^2:ℝ):ℂ) ∈ ball c r) ∧
      AnalyticOnNhd ℂ (profile a M) (closedBall c r) := by
  let b := ∑ i, ‖p i‖^2
  have hb : 0 ≤ b := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine ⟨b,b+M^2/2,by positivity,fun i => ?_,fun z hz => ?_⟩
  · have hi : ‖p i‖^2 ≤ b := Finset.single_le_sum (f := fun i => ‖p i‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    nlinarith
  · apply analytic_profile
    rw [mem_closedBall,dist_eq_norm] at hz
    have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans hz)).1
    rw [Complex.sub_re,Complex.ofReal_re] at h
    nlinarith

end UV.SectorPlane.Trial
