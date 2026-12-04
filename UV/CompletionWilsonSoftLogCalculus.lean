import UV.CompletionWilsonSoftZeroWeight
import Lean.Util.CollectAxioms

/-! Mixed logarithmic calculus for the genuine restored Wilson source.

The logarithm is locally normalized at the nonzero zero-field value.
The scalar derivative rule is obtained from the existing actual finite
Jacobi theorem on a one-dimensional matrix, so its local logarithm
branch conditions are not assumed. The restoring exponential is then
differentiated along with the full nonlinear determinant.
-/

noncomputable section
open Matrix MeasureTheory Finset Filter Set
open scoped Topology ComplexConjugate ComplexInnerProductSpace Matrix.Norms.L2Operator
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

theorem soft_partial_source_holomorphic {F : ℂ × ℂ → ℂ}
    (hF : ContDiff ℂ 2 F) (y : ℂ) :
    Differentiable ℂ (fun x : ℂ => deriv (fun v : ℂ => F (x, v)) y) := by
  have hd : ContDiff ℂ 1
      (fun x : ℂ => fderiv ℂ (fun v : ℂ => F (x, v)) y (1 : ℂ)) :=
    hF.fderiv_apply (f := fun x v : ℂ => F (x, v))
      (g := fun _ : ℂ => y) (k := fun _ : ℂ => (1 : ℂ))
      contDiff_const contDiff_const (by norm_num)
  simpa only [fderiv_deriv] using hd.differentiable (by norm_num)

/-- Scalar mixed differentiation at a nonzero, locally normalized
source. This is the one-dimensional specialization of Jacobi's rule. -/
theorem soft_mixed_negative_log {F : ℂ × ℂ → ℂ} {U V C : ℂ}
    (hn : F (0, 0) ≠ 0)
    (first : HasDerivAt (fun x : ℂ => F (x, 0)) U 0)
    (second : ∀ x : ℂ, DifferentiableAt ℂ (fun y : ℂ => F (x, y)) 0)
    (mixed : HasDerivAt (fun x : ℂ => deriv (fun y : ℂ => F (x, y)) 0) C 0)
    (atZero : deriv (fun y : ℂ => F (0, y)) 0 = V) :
    deriv (fun x : ℂ => deriv (fun y : ℂ => -Complex.log (F (x, y) / F (0, 0))) 0) 0 =
      U * V / F (0, 0) ^ 2 - C / F (0, 0) := by
  let D := fun x y : ℂ => F (x, y) • (1 : Matrix Unit Unit ℂ)
  have dy (x : ℂ) : HasDerivAt (D x)
      (deriv (fun y : ℂ => F (x, y)) 0 • (1 : Matrix Unit Unit ℂ)) 0 :=
    (second x).hasDerivAt.smul_const _
  have dxy : HasDerivAt (fun x : ℂ => deriv (D x) 0) (C • (1 : Matrix Unit Unit ℂ)) 0 := by
    simp_rw [(dy _).deriv]
    exact mixed.smul_const _
  have un : IsUnit (D 0 0) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    simpa [D, Matrix.det_smul] using hn
  have iv : Ring.inverse (D 0 0) = (F (0, 0))⁻¹ • (1 : Matrix Unit Unit ℂ) := by
    rw [← Matrix.nonsing_inv_eq_ringInverse]
    apply Matrix.inv_eq_right_inv
    simp [D, hn]
  have h := finite_mixed_relative un (first.smul_const (1 : Matrix Unit Unit ℂ))
    (Eventually.of_forall fun x => (dy x).differentiableAt) dxy
    (by rw [(dy 0).deriv, atZero])
  dsimp only at h
  rw [iv] at h
  simp only [D, Matrix.det_smul, Fintype.card_unique, pow_one, Matrix.det_one,
    mul_one, smul_mul_smul, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul, Nat.cast_one] at h
  rw [h]
  field_simp

set_option maxHeartbeats 1200000 in
theorem soft_negative_log_exp_product_mixed {P G : ℂ × ℂ → ℂ}
    (hP : ContDiff ℂ 2 P) (hG : ContDiff ℂ 2 G) (hn : P (0, 0) ≠ 0) :
    deriv (fun x : ℂ => deriv (fun y : ℂ =>
      -Complex.log ((Complex.exp (G (x, y)) * P (x, y)) /
        (Complex.exp (G (0, 0)) * P (0, 0)))) 0) 0 =
      deriv (fun x : ℂ => deriv (fun y : ℂ => -Complex.log (P (x, y) / P (0, 0))) 0) 0 -
        deriv (fun x : ℂ => deriv (fun y : ℂ => G (x, y)) 0) 0 := by
  have px := (((hP.differentiable (by norm_num)).comp
    (by fun_prop : Differentiable ℂ (fun x : ℂ => (x, (0 : ℂ))))) 0).hasDerivAt
  have gx := (((hG.differentiable (by norm_num)).comp
    (by fun_prop : Differentiable ℂ (fun x : ℂ => (x, (0 : ℂ))))) 0).hasDerivAt
  have py (x : ℂ) := (((hP.differentiable (by norm_num)).comp
    (by fun_prop : Differentiable ℂ (fun y : ℂ => (x, y)))) 0).hasDerivAt
  have gy (x : ℂ) := (((hG.differentiable (by norm_num)).comp
    (by fun_prop : Differentiable ℂ (fun y : ℂ => (x, y)))) 0).hasDerivAt
  have pxy := (soft_partial_source_holomorphic hP 0 0).hasDerivAt
  have gxy := (soft_partial_source_holomorphic hG 0 0).hasDerivAt
  have wy (x : ℂ) := (gy x).cexp.mul (py x)
  have wx := gx.cexp.mul px
  have wxy := ((gx.cexp.mul gxy).mul px).add (gx.cexp.mul pxy)
  have wxy' := wxy.congr_of_eventuallyEq (f₁ :=
    fun x : ℂ => deriv (fun y : ℂ => Complex.exp (G (x, y)) * P (x, y)) 0)
    (Eventually.of_forall fun x => (wy x).deriv)
  have hw := soft_mixed_negative_log (F := fun z => Complex.exp (G z) * P z) (mul_ne_zero (Complex.exp_ne_zero _) hn)
    wx (fun x => (wy x).differentiableAt) wxy' (wy 0).deriv
  have hp := soft_mixed_negative_log (F := P) hn px (fun x => (py x).differentiableAt) pxy (py 0).deriv
  rw [hw, hp]
  simp only [Function.comp_def, Pi.mul_apply]
  field_simp [Complex.exp_ne_zero, hn]
  ring

def softTraceCorrection {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode)
    (s : Finset TorusMode) (z : ℂ × ℂ) : ℂ :=
  softRestoredFirstTrace R M w e h probe q z -
    (softModeSection s (softNonlinearHS hR M w e h probe q z)).trace

theorem soft_trace_correction_contDiff {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) (s : Finset TorusMode) :
    ContDiff ℂ (⊤ : ℕ∞) (softTraceCorrection hR M w e h probe q s) := by
  let tr := (Matrix.traceLinearMap (Fin 4 × s) ℂ ℂ).toContinuousLinearMap
  exact (soft_restored_first_trace_contDiff R M w e h probe q).sub
    (tr.contDiff.comp ((softModeSection s).contDiff.comp
      (soft_nonlinear_hs_contDiff hR M w e h probe q)))

theorem soft_actual_mode_matrix_contDiff {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) (s : Finset TorusMode) :
    ContDiff ℂ (⊤ : ℕ∞) (fun z : ℂ × ℂ => softActualModeMatrix hR M w e h probe q s z.1 z.2) :=
  contDiff_const.add ((softModeSection s).contDiff.comp (soft_nonlinear_hs_contDiff hR M w e h probe q))

theorem soft_actual_mode_det_contDiff {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) (s : Finset TorusMode) :
    ContDiff ℂ (⊤ : ℕ∞)
      (fun z : ℂ × ℂ => (softActualModeMatrix hR M w e h probe q s z.1 z.2).det) := by
  have detsmooth : ContDiff ℂ (⊤ : ℕ∞)
      (fun A : Matrix (Fin 4 × s) (Fin 4 × s) ℂ => A.det) := by
    have en (i j : Fin 4 × s) : ContDiff ℂ (⊤ : ℕ∞)
        (fun A : Matrix (Fin 4 × s) (Fin 4 × s) ℂ => A i j) :=
      (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.contDiff
    simp only [Matrix.det_apply']
    apply ContDiff.sum
    intro σ _
    apply ContDiff.mul contDiff_const
    exact contDiff_prod (fun i _ => en (σ i) i)
  exact detsmooth.comp (soft_actual_mode_matrix_contDiff hR M w e h probe q s)

theorem soft_trace_correction_mixed {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) (s : Finset TorusMode) :
    HasDerivAt (fun x : ℂ => deriv
      (fun y : ℂ => softTraceCorrection hR M w e h probe q s (x, y)) 0)
      ((((4 * e ^ 2 * w * (h probe) ^ 2 * (2 * Real.pi * R) ^ 4 *
          boxKernel R (h probe) / M : ℝ) : ℂ)) -
        (softModeSection s (softHSMark hR M w e h probe 2 0)).trace) 0 := by
  let tr := (Matrix.traceLinearMap (Fin 4 × s) ℂ ℂ).toContinuousLinearMap
  let T := tr.comp (softModeSection s)
  have hy (x : ℂ) := (((soft_nonlinear_hs_differentiable hR M w e h probe q).comp
    (by fun_prop : Differentiable ℂ (fun y : ℂ => (x, y)))) 0).hasDerivAt
  have fy (x : ℂ) := ((((soft_restored_first_trace_contDiff R M w e h probe q).differentiable
    (by decide)).comp (by fun_prop : Differentiable ℂ (fun y : ℂ => (x, y)))) 0).hasDerivAt
  have he (x : ℂ) : deriv (fun y : ℂ => softTraceCorrection hR M w e h probe q s (x, y)) 0 =
      deriv (fun y : ℂ => softRestoredFirstTrace R M w e h probe q (x, y)) 0 -
      T (deriv (fun y : ℂ => softNonlinearHS hR M w e h probe q (x, y)) 0) :=
    ((fy x).sub (T.hasFDerivAt.comp_hasDerivAt 0 (hy x))).deriv
  have first : HasDerivAt
      (fun x : ℂ => deriv (fun y : ℂ => softRestoredFirstTrace R M w e h probe q (x, y)) 0)
      (((4 * e ^ 2 * w * (h probe) ^ 2 * (2 * Real.pi * R) ^ 4 *
        boxKernel R (h probe) / M : ℝ) : ℂ)) 0 := by
    simpa only [softRestoredFirstTrace, deriv_const_add] using
      soft_restored_trace_mixed R M w e (h probe) q
  simp_rw [he]
  exact first.sub (T.hasFDerivAt.comp_hasDerivAt 0
    (soft_nonlinear_hs_contact hR M w e h probe q))

theorem soft_restored_cut_log_hessian {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (e : ℝ) (h : Fin 4 → ℝ) (hh : ∀ j, h j ∈ Icc (1 : ℝ) 2)
    (probe : Fin 4) (q : TorusMode) (s : Finset TorusMode) :
    deriv (fun x : ℂ => deriv (fun y : ℂ => -Complex.log
      (softNonlinearCutWeight hR M w e h probe q (spinBox s) (x, y) /
        softNonlinearCutWeight hR M w e h probe q (spinBox s) (0, 0))) 0) 0 =
      deriv (fun x : ℂ => deriv (fun y : ℂ => -Complex.log
        ((softActualModeMatrix hR M w e h probe q s x y).det /
          (softActualModeMatrix hR M w e h probe q s 0 0).det)) 0) 0 +
        (softModeSection s (softHSMark hR M w e h probe 2 0)).trace -
          (((4 * e ^ 2 * w * (h probe) ^ 2 * (2 * Real.pi * R) ^ 4 *
            boxKernel R (h probe) / M : ℝ) : ℂ)) := by
  have hn : (softActualModeMatrix hR M w e h probe q s 0 0).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (soft_actual_zero_unit hR hw hM e h hh probe q s))
  have hc := soft_negative_log_exp_product_mixed
    (contDiff_infty.mp (soft_actual_mode_det_contDiff hR M w e h probe q s) 2)
    (contDiff_infty.mp (soft_trace_correction_contDiff hR M w e h probe q s) 2) hn
  simp_rw [soft_cut_weight_actual_matrix]
  dsimp only at hc
  unfold softTraceCorrection at hc
  rw [hc]
  have hcorr := (soft_trace_correction_mixed hR M w e h probe q s).deriv
  unfold softTraceCorrection at hcorr
  rw [hcorr]
  ring

/-- The finite source appearing in the determinant construction,
including its full nonlinear phase and restoring trace, has the
claimed routed-response limit after mixed differentiation. -/
theorem soft_restored_cut_response_limit {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (e : ℝ) (h : Fin 4 → ℝ) (hh : ∀ j, h j ∈ Icc (1 : ℝ) 2)
    (probe : Fin 4) (q : TorusMode) (hq : q probe = 0) :
    Tendsto (fun s : Finset TorusMode =>
      (deriv (fun x : ℂ => deriv (fun y : ℂ => -Complex.log
        (softNonlinearCutWeight hR M w e h probe q (spinBox s) (x, y) /
          softNonlinearCutWeight hR M w e h probe q (spinBox s) (0, 0))) 0) 0).re /
        (2 * Real.pi * R) ^ 4) atTop (𝓝 (routedResponse R M w e h probe q)) := by
  apply (soft_actual_matrix_response_limit hR hw hM e h hh probe q hq).congr
  intro s
  rw [soft_restored_cut_log_hessian hR hw hM e h hh probe q s,
    soft_mark_mode_section hR M w e h probe 2 0 (by rfl) s,
    neg_zero, soft_shifted_mode_trace]
  simp only [Matrix.smul_mul, one_mul, Complex.sub_re, Complex.ofReal_re]
  rw [Finset.sum_coe_sort s (fun k => (softPrincipalInverse R M k • linkMode probe w ((k probe : ℝ) / R) (h probe) e 2).trace)]
  generalize ((deriv (fun x : ℂ => deriv (fun y : ℂ => -Complex.log
    ((softActualModeMatrix hR M w e h probe q s x y).det /
      (softActualModeMatrix hR M w e h probe q s 0 0).det)) 0) 0) +
    ∑ k ∈ s, (softPrincipalInverse R M k • linkMode probe w ((k probe : ℝ) / R) (h probe) e 2).trace).re = response
  have hv : (2 * Real.pi * R) ^ 4 ≠ 0 := by
    have hRp : 0 < R := zero_lt_one.trans_le hR
    positivity
  field_simp
  ring

end UV.WilsonSoft

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Wilson logarithmic source audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WilsonSoft.soft_partial_source_holomorphic,
    `UV.WilsonSoft.soft_mixed_negative_log,
    `UV.WilsonSoft.soft_negative_log_exp_product_mixed,
    `UV.WilsonSoft.soft_actual_mode_det_contDiff,
    `UV.WilsonSoft.soft_trace_correction_mixed,
    `UV.WilsonSoft.soft_restored_cut_log_hessian,
    `UV.WilsonSoft.soft_restored_cut_response_limit]
  for name in roots do
    unless env.contains name do throwError "Missing Wilson logarithmic source root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Wilson logarithmic source axiom {dependency}"
  Lean.logInfo m!"Wilson logarithmic source roots passed: {roots.size}"
  Lean.logInfo m!"Wilson logarithmic source namespace audit passed: {names.length}"
  Lean.logInfo m!"Wilson logarithmic source transitive axioms: {state.axioms.toList}"
