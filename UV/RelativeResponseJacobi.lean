import UV.ZeroRealJacobi

/-! Mixed variations of the actual finite relative determinant.
Real source coordinates are used. The branch of the complex logarithm
can be any differentiable local choice. -/
noncomputable section
open Filter Matrix
open scoped Matrix.Norms.Frobenius Topology

namespace UV.ThermalTrace
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem relative_factor (D W : Matrix ι ι ℂ) (hD : IsUnit D) :
    (D+W).det / D.det = (1 + D⁻¹ * W).det := by
  have h : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
  apply (div_eq_iff h.ne_zero).mpr
  rw [mul_comm,← Matrix.det_mul,mul_add,mul_one,← mul_assoc, Matrix.mul_nonsing_inv _ h,one_mul]

theorem relative_log_chart {D W : ℝ → Matrix ι ι ℂ} {L : ℝ → ℂ} {J : Matrix ι ι ℂ}
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), IsUnit (D t))
    (chart : ∀ᶠ t in 𝓝 (0:ℝ), Complex.exp (L t) = (D t + W t).det / (D t).det)
    (hL : DifferentiableAt ℝ L 0)
    (hj : HasDerivAt (fun t => (D t)⁻¹ * W t) J 0) :
    deriv L 0 = ((1 + (D 0)⁻¹ * W 0)⁻¹ * J).trace := by
  let A := fun t => 1 + (D t)⁻¹ * W t
  have e : (fun t => (A t).det) =ᶠ[𝓝 0] fun t => Complex.exp (L t) := by
    filter_upwards [hd, chart] with t d h
    exact ((relative_factor (D t) (W t) d).symm.trans h.symm)
  rw [← jacobi_ratio (A := A) (hj.const_add 1), e.deriv_eq, hL.hasDerivAt.cexp.deriv,
    show (A 0).det = _ from e.self_of_nhds]
  exact ((div_eq_iff (Complex.exp_ne_zero (L 0))).mpr (mul_comm ..)).symm

/-- D+W and D are the actual numerator and denominator on a local chart.
The slice v is the j variation and u the i variation. No affine dependence
on the source is required. The direct contact Xij survives. -/
theorem relative_log_hessian {D W : ℝ → ℝ → Matrix ι ι ℂ} {L : ℝ → ℝ → ℂ}
    {Xj : ℝ → Matrix ι ι ℂ} {Xi Xij : Matrix ι ι ℂ}
    (hd : ∀ᶠ u in 𝓝 (0:ℝ), ∀ᶠ v in 𝓝 (0:ℝ), IsUnit (D u v))
    (chart : ∀ᶠ u in 𝓝 (0:ℝ), ∀ᶠ v in 𝓝 (0:ℝ),
      Complex.exp (L u v) = (D u v + W u v).det / (D u v).det)
    (hL : ∀ᶠ u in 𝓝 (0:ℝ), DifferentiableAt ℝ (L u) 0)
    (hj : ∀ᶠ u in 𝓝 (0:ℝ), HasDerivAt (fun v => (D u v)⁻¹ * W u v) (Xj u) 0)
    (hi : HasDerivAt (fun u => (D u 0)⁻¹ * W u 0) Xi 0)
    (hij : HasDerivAt Xj Xij 0)
    (hu : IsUnit (1 + (D 0 0)⁻¹ * W 0 0)) :
    let R := (1 + (D 0 0)⁻¹ * W 0 0)⁻¹
    HasDerivAt (fun u => deriv (L u) 0)
      (R * Xij - R * Xj 0 * R * Xi).trace 0 := by
  let A := fun u => 1 + (D u 0)⁻¹ * W u 0
  have e : (fun u => deriv (L u) 0) =ᶠ[𝓝 0] fun u => ((A u)⁻¹ * Xj u).trace := by
    filter_upwards [hd,chart,hL,hj] with u d c l j
    exact relative_log_chart (D := D u) (W := W u) d c l j
  have h := trace_path ((matrix_inverse_path (A := A) (hi.const_add 1) hu).fun_mul hij)
  refine (h.congr_of_eventuallyEq e).congr_deriv ?_
  let R := (A 0)⁻¹
  change (-(R*Xi*R)*Xj 0 + R*Xij).trace = (R*Xij-R*Xj 0*R*Xi).trace
  rw [neg_mul,trace_add,trace_neg,trace_sub,mul_assoc (R*Xi) R,
    mul_assoc (R*Xj 0) R,Matrix.trace_mul_comm (R*Xi)]
  abel_nf

end UV.ThermalTrace
