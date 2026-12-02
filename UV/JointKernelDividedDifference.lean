import UV.BallChiuIdentity
import Mathlib.Analysis.Complex.RealDeriv

/-! A jointly continuous divided difference for the literal massive
inverse kernel. This strengthens the fixed-base one-variable limit. -/
noncomputable section
open Filter Set Real
open scoped Topology InnerProductSpace

namespace UV

theorem inverseKernel_continuous (a M : ℝ) : Continuous (fun u : ℝ => (kernel a M u)⁻¹) := by
  simp_rw [inverse_kernel_eq_exp]
  unfold depthProfile
  fun_prop

theorem exp_dslope_continuous : Continuous (dslope Real.exp 0) := by
  rw [← continuousOn_univ]
  exact (continuousOn_dslope (by simp)).mpr
    ⟨Real.continuous_exp.continuousOn, Real.differentiable_exp.differentiableAt⟩

def inverseKernelJointSlope (a M u v : ℝ) : ℝ :=
  (kernel a M u)⁻¹ * a *
    dslope Real.exp 0 (a * (Real.sqrt (v + M ^ 2) - Real.sqrt (u + M ^ 2))) /
      (Real.sqrt (v + M ^ 2) + Real.sqrt (u + M ^ 2))

theorem inverseKernel_dslope_formula (a M : ℝ) {u v : ℝ}
    (hu : 0 < u + M ^ 2) (hv : 0 < v + M ^ 2) :
    dslope (fun w : ℝ => (kernel a M w)⁻¹) u v = inverseKernelJointSlope a M u v := by
  have hsu : 0 < Real.sqrt (u + M^2) := Real.sqrt_pos.mpr hu
  have hsv : 0 < Real.sqrt (v + M^2) := Real.sqrt_pos.mpr hv
  have hd : Real.sqrt (v + M^2) + Real.sqrt (u + M^2) ≠ 0 := by positivity
  by_cases hvu : v = u
  · subst v
    rw [dslope_same, (inverseKernel_invariant_hasDerivAt a M hu.ne').deriv]
    simp only [inverseKernelJointSlope, sub_self, mul_zero, dslope_same,
      Real.deriv_exp, Real.exp_zero, mul_one]
    ring
  · rw [dslope_of_ne _ hvu, slope_def_module, smul_eq_mul, ← div_eq_inv_mul]
    apply (div_eq_iff (sub_ne_zero.mpr hvu)).mpr
    have hsq : v - u = (Real.sqrt (v + M^2) - Real.sqrt (u + M^2)) *
        (Real.sqrt (v + M^2) + Real.sqrt (u + M^2)) := by
      nlinarith [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]
    have hexp := sub_smul_dslope Real.exp 0
      (a * (Real.sqrt (v + M^2) - Real.sqrt (u + M^2)))
    simp only [sub_zero, smul_eq_mul, Real.exp_zero] at hexp
    have hproduct : (kernel a M u)⁻¹ *
        Real.exp (a * (Real.sqrt (v + M^2) - Real.sqrt (u + M^2))) =
          (kernel a M v)⁻¹ := by
      simp_rw [inverse_kernel_eq_exp]
      rw [← Real.exp_add]
      congr 1
      unfold depthProfile
      ring
    calc
      _ = (kernel a M u)⁻¹ *
          (Real.exp (a * (Real.sqrt (v + M^2) - Real.sqrt (u + M^2))) - 1) := by
            rw [mul_sub, hproduct, mul_one]
      _ = inverseKernelJointSlope a M u v * (v - u) := by
        rw [← hexp, hsq]
        unfold inverseKernelJointSlope
        field_simp

theorem inverseKernel_joint_dslope_continuousAt (a : ℝ) {M : ℝ} (hM : 0 < M) :
    ContinuousAt (fun p : ℝ × ℝ => dslope (fun u : ℝ => (kernel a M u)⁻¹) p.1 p.2) (0, 0) := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => inverseKernelJointSlope a M p.1 p.2) (0, 0) := by
    unfold inverseKernelJointSlope
    apply ContinuousAt.div
    · exact (((inverseKernel_continuous a M).continuousAt.comp continuousAt_fst).mul
        continuousAt_const).mul
        (exp_dslope_continuous.continuousAt.comp (by fun_prop))
    · fun_prop
    · simp only [zero_add, Real.sqrt_sq hM.le]
      positivity
  apply hc.congr_of_eventuallyEq
  have hfst : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), 0 < p.1 + M^2 :=
    (continuous_fst.add continuous_const).continuousAt.eventually (lt_mem_nhds (by positivity))
  have hsnd : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), 0 < p.2 + M^2 :=
    (continuous_snd.add continuous_const).continuousAt.eventually (lt_mem_nhds (by positivity))
  filter_upwards [hfst, hsnd] with p hp hq
  exact inverseKernel_dslope_formula a M hp hq

theorem inverseKernel_complex_dslope (a M u v : ℝ) (hu : u + M^2 ≠ 0) :
    dslope (fun w : ℝ => (((kernel a M w)⁻¹ : ℝ) : ℂ)) u v =
      ((dslope (fun w : ℝ => (kernel a M w)⁻¹) u v : ℝ) : ℂ) := by
  exact Complex.ofRealCLM.dslope_comp (fun w : ℝ => (kernel a M w)⁻¹) u v
    (fun _ => (inverseKernel_invariant_hasDerivAt a M hu).differentiableAt)

theorem inverseKernel_complex_joint_dslope_continuousAt (a : ℝ) {M : ℝ} (hM : 0 < M) :
    ContinuousAt (fun p : ℝ × ℝ => dslope (fun u : ℝ => (((kernel a M u)⁻¹ : ℝ) : ℂ)) p.1 p.2)
      (0, 0) := by
  have hc := Complex.continuous_ofReal.continuousAt.comp
    (inverseKernel_joint_dslope_continuousAt a hM)
  apply hc.congr_of_eventuallyEq
  have hfst : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), 0 < p.1 + M^2 :=
    (continuous_fst.add continuous_const).continuousAt.eventually (lt_mem_nhds (by positivity))
  filter_upwards [hfst] with p hp
  exact inverseKernel_complex_dslope a M p.1 p.2 hp.ne'

theorem dslope_complex_const_mul (c : ℂ) (f : ℝ → ℂ) (u v : ℝ)
    (hf : DifferentiableAt ℝ f u) :
    dslope (fun w => c * f w) u v = c * dslope f u v := by
  by_cases hv : v = u
  · subst v
    simp only [dslope_same, deriv_const_mul c hf]
  · simp only [dslope_of_ne _ hv, slope_def_module, Complex.real_smul, mul_sub]
    ring

/-- The entire two-momentum Ball--Chiu vertex is jointly continuous at
zero for positive kernel mass, in every continuous Clifford representation. -/
theorem massive_ballChiu_joint_origin
    {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℂ A]
    (slash : E →L[ℝ] A) (a m : ℝ) {M : ℝ} (hM : 0 < M) (v : E) :
    ContinuousAt (fun p : E × E => ballChiuContract slash.toLinearMap
      (fun u => (((kernel a M u)⁻¹ : ℝ) : ℂ))
      (fun u => (m : ℂ) * (((kernel a M u)⁻¹ : ℝ) : ℂ)) p.1 p.2 v) (0, 0) := by
  let Ac : ℝ → ℂ := fun u => (((kernel a M u)⁻¹ : ℝ) : ℂ)
  have hA : Continuous Ac := Complex.continuous_ofReal.comp (inverseKernel_continuous a M)
  have hmap : Tendsto (fun p : E × E => (‖p.2‖^2, ‖p.1‖^2))
      (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    have hh : ContinuousAt (fun p : E × E => (‖p.2‖^2, ‖p.1‖^2)) (0, 0) := by fun_prop
    simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using hh.tendsto
  have hAs : ContinuousAt (fun p : E × E => dslope Ac (‖p.2‖^2) (‖p.1‖^2)) (0, 0) := by
    have hh := (inverseKernel_complex_joint_dslope_continuousAt a hM).tendsto.comp hmap
    simpa only [Function.comp_def, Ac, ContinuousAt, norm_zero,
      zero_pow (by decide : 2 ≠ 0)] using hh
  have hBs : ContinuousAt (fun p : E × E =>
      dslope (fun u => (m : ℂ) * (((kernel a M u)⁻¹ : ℝ) : ℂ)) (‖p.2‖^2) (‖p.1‖^2)) (0, 0) := by
    have he : (fun p : E × E =>
        dslope (fun u => (m : ℂ) * (((kernel a M u)⁻¹ : ℝ) : ℂ)) (‖p.2‖^2) (‖p.1‖^2)) =
        fun p => (m : ℂ) * dslope Ac (‖p.2‖^2) (‖p.1‖^2) := by
      funext p
      apply dslope_complex_const_mul
      exact ((inverseKernel_invariant_hasDerivAt a M (by positivity)).ofReal_comp).differentiableAt
    rw [he]
    exact continuousAt_const.mul hAs
  change ContinuousAt (fun p : E × E =>
    (Complex.I * ((Ac (‖p.1‖^2) + Ac (‖p.2‖^2)) / 2)) • slash v +
      (⟪p.1 + p.2, v⟫_ℝ : ℂ) •
        ((Complex.I / 2 * dslope Ac (‖p.2‖^2) (‖p.1‖^2)) • (slash p.1 + slash p.2) +
          dslope (fun u => (m : ℂ) * (((kernel a M u)⁻¹ : ℝ) : ℂ)) (‖p.2‖^2) (‖p.1‖^2) • (1 : A))) (0, 0)
  apply ContinuousAt.add
  · apply ContinuousAt.smul _ continuousAt_const
    apply ContinuousAt.mul continuousAt_const
    exact ((hA.continuousAt.comp (by fun_prop)).add
      (hA.continuousAt.comp (by fun_prop))).div_const 2
  · apply ContinuousAt.smul (by fun_prop)
    exact ((continuousAt_const.mul hAs).smul
      ((slash.continuous.continuousAt.comp continuousAt_fst).add
        (slash.continuous.continuousAt.comp continuousAt_snd))).add
      (hBs.smul continuousAt_const)

end UV
