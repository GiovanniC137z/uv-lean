import UV.CompletionWilsonSoftRestoredSource
import Lean.Util.CollectAxioms

/-! Genuine Fourier jets of the nonlinear Wilson source.

The two first marks and the contact below are obtained by differentiating
the same uniform-norm phase and the same bounded HS insertion. No
multiaffine substitute is used for the determinant. Finite compression
is a bounded linear map, so these jets give the ordinary finite-matrix
logarithmic derivative with its two actual inverse factors.
-/

noncomputable section
open Matrix MeasureTheory Finset Filter Set
open scoped Topology ComplexConjugate ComplexInnerProductSpace Matrix.Norms.L2Operator
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

private abbrev Slot := FourierSpinSlot

def softPhaseInsertion {R : ℝ} (hR : 1 ≤ R) (M w : ℝ)
    (h : Fin 4 → ℝ) (axis : Fin 4) (σ : ℝ) : SoftPhaseSpace →L[ℂ] HSKernel Slot :=
  (softFourierLeg (softPrincipalInverse R M) (soft_principal_inverse_square hR M)
    axis (σ * h axis / R) (wilsonVisitSpin axis σ (h axis) w)).comp
      (ContinuousMap.toLp 2 normalizedTorusVolume ℂ)

def softHSMark {R : ℝ} (hR : 1 ≤ R) (M w e : ℝ) (h : Fin 4 → ℝ)
    (probe : Fin 4) (n : ℕ) (transfer : TorusMode) : HSKernel Slot :=
  softPhaseInsertion hR M w h probe 1
    ((softPhaseGenerator 1 e (h probe) ^ n) • torusCharacter transfer) +
  softPhaseInsertion hR M w h probe (-1)
    ((softPhaseGenerator (-1) e (h probe) ^ n) • torusCharacter transfer)

private theorem soft_hs_sum_insertions {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) (z : ℂ × ℂ) :
    softNonlinearHS hR M w e h probe q z =
      ∑ axis : Fin 4,
        (softPhaseInsertion hR M w h axis 1 (softLinkSource probe q e h axis true z) +
        softPhaseInsertion hR M w h axis (-1) (softLinkSource probe q e h axis false z)) := by
  simp only [softNonlinearHS, softPhaseInsertion, ContinuousLinearMap.comp_apply,
    one_mul, neg_one_mul]

private theorem soft_phase_first_zero (q : TorusMode) (c : ℂ) :
    HasDerivAt (fun x : ℂ => softNonlinearPhase q c (x, 0)) (c • torusCharacter q) 0 := by
  simpa only [soft_nonlinear_phase_zero, one_mul] using soft_nonlinear_phase_fst q c 0 0

private theorem soft_phase_second_zero (q : TorusMode) (c : ℂ) :
    HasDerivAt (fun y : ℂ => softNonlinearPhase q c (0, y)) (c • torusCharacter (-q)) 0 := by
  simpa only [soft_nonlinear_phase_zero, one_mul] using soft_nonlinear_phase_snd q c 0 0

theorem soft_nonlinear_hs_first {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) :
    HasDerivAt (fun x : ℂ => softNonlinearHS hR M w e h probe q (x, 0))
      (softHSMark hR M w e h probe 1 q) 0 := by
  simp_rw [soft_hs_sum_insertions]
  have hd : HasDerivAt
      (fun x : ℂ => ∑ axis : Fin 4,
        (softPhaseInsertion hR M w h axis 1 (softLinkSource probe q e h axis true (x, 0)) +
        softPhaseInsertion hR M w h axis (-1) (softLinkSource probe q e h axis false (x, 0))))
      (∑ axis : Fin 4, if axis = probe then softHSMark hR M w e h probe 1 q else 0) 0 := by
    apply HasDerivAt.fun_sum
    intro axis _
    by_cases ha : axis = probe
    · subst axis
      simp only [softLinkSource, softHSMark, pow_one, if_true]
      exact ((softPhaseInsertion hR M w h probe 1).hasFDerivAt.comp_hasDerivAt 0
        (soft_phase_first_zero q (softPhaseGenerator 1 e (h probe)))).add
        ((softPhaseInsertion hR M w h probe (-1)).hasFDerivAt.comp_hasDerivAt 0
          (soft_phase_first_zero q (softPhaseGenerator (-1) e (h probe))))
    · simp only [if_neg ha, softLinkSource]
      exact hasDerivAt_const _ _
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, if_true] using hd

theorem soft_nonlinear_hs_second {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) :
    HasDerivAt (fun y : ℂ => softNonlinearHS hR M w e h probe q (0, y))
      (softHSMark hR M w e h probe 1 (-q)) 0 := by
  simp_rw [soft_hs_sum_insertions]
  have hd : HasDerivAt
      (fun y : ℂ => ∑ axis : Fin 4,
        (softPhaseInsertion hR M w h axis 1 (softLinkSource probe q e h axis true (0, y)) +
        softPhaseInsertion hR M w h axis (-1) (softLinkSource probe q e h axis false (0, y))))
      (∑ axis : Fin 4, if axis = probe then softHSMark hR M w e h probe 1 (-q) else 0) 0 := by
    apply HasDerivAt.fun_sum
    intro axis _
    by_cases ha : axis = probe
    · subst axis
      simp only [softLinkSource, softHSMark, pow_one, if_true]
      exact ((softPhaseInsertion hR M w h probe 1).hasFDerivAt.comp_hasDerivAt 0
        (soft_phase_second_zero q (softPhaseGenerator 1 e (h probe)))).add
        ((softPhaseInsertion hR M w h probe (-1)).hasFDerivAt.comp_hasDerivAt 0
          (soft_phase_second_zero q (softPhaseGenerator (-1) e (h probe))))
    · simp only [if_neg ha, softLinkSource]
      exact hasDerivAt_const _ _
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, if_true] using hd

private theorem soft_hs_second_at {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) (x : ℂ) :
    deriv (fun y : ℂ => softNonlinearHS hR M w e h probe q (x, y)) 0 =
      softPhaseInsertion hR M w h probe 1
        (deriv (fun y : ℂ => softNonlinearPhase q (softPhaseGenerator 1 e (h probe)) (x, y)) 0) +
      softPhaseInsertion hR M w h probe (-1)
        (deriv (fun y : ℂ => softNonlinearPhase q (softPhaseGenerator (-1) e (h probe)) (x, y)) 0) := by
  let D := softPhaseInsertion hR M w h probe 1
      (deriv (fun y : ℂ => softNonlinearPhase q (softPhaseGenerator 1 e (h probe)) (x, y)) 0) +
    softPhaseInsertion hR M w h probe (-1)
      (deriv (fun y : ℂ => softNonlinearPhase q (softPhaseGenerator (-1) e (h probe)) (x, y)) 0)
  have hd : HasDerivAt (fun y : ℂ => softNonlinearHS hR M w e h probe q (x, y))
      (∑ axis : Fin 4, if axis = probe then D else 0) 0 := by
    simp_rw [soft_hs_sum_insertions]
    apply HasDerivAt.fun_sum
    intro axis _
    by_cases ha : axis = probe
    · subst axis
      simp only [softLinkSource, if_true]
      exact ((softPhaseInsertion hR M w h probe 1).hasFDerivAt.comp_hasDerivAt 0
        (soft_nonlinear_phase_snd q (softPhaseGenerator 1 e (h probe)) x 0).differentiableAt.hasDerivAt).add
        ((softPhaseInsertion hR M w h probe (-1)).hasFDerivAt.comp_hasDerivAt 0
          (soft_nonlinear_phase_snd q (softPhaseGenerator (-1) e (h probe)) x 0).differentiableAt.hasDerivAt)
    · simp only [if_neg ha, softLinkSource]
      exact hasDerivAt_const _ _
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, if_true] using hd.deriv

theorem soft_nonlinear_hs_contact {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) :
    HasDerivAt (fun x : ℂ => deriv
      (fun y : ℂ => softNonlinearHS hR M w e h probe q (x, y)) 0)
      (softHSMark hR M w e h probe 2 0) 0 := by
  simp_rw [soft_hs_second_at]
  simpa only [softHSMark, soft_character_zero] using
    ((softPhaseInsertion hR M w h probe 1).hasFDerivAt.comp_hasDerivAt 0
      (soft_nonlinear_phase_mixed q (softPhaseGenerator 1 e (h probe)))).add
      ((softPhaseInsertion hR M w h probe (-1)).hasFDerivAt.comp_hasDerivAt 0
        (soft_nonlinear_phase_mixed q (softPhaseGenerator (-1) e (h probe))))

def softModeSection (s : Finset TorusMode) :
    HSKernel Slot →L[ℂ] Matrix (Fin 4 × s) (Fin 4 × s) ℂ :=
  ∑ i : Fin 4 × s, ∑ j : Fin 4 × s,
    (entryFunctional (i.1, i.2.val) (j.1, j.2.val)).smulRight (Matrix.single i j 1)

theorem soft_mode_section_apply (s : Finset TorusMode) (A : HSKernel Slot) :
    softModeSection s A = spinCut (matrixEntry A) s := by
  ext i j
  simp [softModeSection, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    Matrix.sum_apply, Matrix.single, Matrix.of_apply, ite_and, spinCut, entryFunctional, matrixEntry]

def softActualModeMatrix {R : ℝ} (hR : 1 ≤ R) (M w e : ℝ) (h : Fin 4 → ℝ)
    (probe : Fin 4) (q : TorusMode) (s : Finset TorusMode) (x y : ℂ) :
    Matrix (Fin 4 × s) (Fin 4 × s) ℂ :=
  1 + softModeSection s (softNonlinearHS hR M w e h probe q (x, y))

/-- Jacobi differentiation of the actual nonlinear compressed Wilson
matrix. The displayed unit premise is the precise finite zero-field
invertibility obligation, to be supplied by the physical mass bound. -/
theorem soft_actual_finite_log_hessian {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) (s : Finset TorusMode)
    (unit : IsUnit (softActualModeMatrix hR M w e h probe q s 0 0)) :
    let S := Ring.inverse (softActualModeMatrix hR M w e h probe q s 0 0)
    let U := softModeSection s (softHSMark hR M w e h probe 1 q)
    let V := softModeSection s (softHSMark hR M w e h probe 1 (-q))
    let C := softModeSection s (softHSMark hR M w e h probe 2 0)
    deriv (fun x : ℂ => deriv (fun y : ℂ =>
      -Complex.log ((softActualModeMatrix hR M w e h probe q s x y).det /
        (softActualModeMatrix hR M w e h probe q s 0 0).det)) 0) 0 =
      (S * U * S * V).trace - (S * C).trace := by
  intro S U V C
  have first : HasDerivAt (fun x : ℂ => softActualModeMatrix hR M w e h probe q s x 0) U 0 :=
    ((softModeSection s).hasFDerivAt.comp_hasDerivAt 0
      (soft_nonlinear_hs_first hR M w e h probe q)).const_add 1
  have second (x : ℂ) : Differentiable ℂ
      (fun y : ℂ => softActualModeMatrix hR M w e h probe q s x y) :=
    ((softModeSection s).differentiable.comp
      ((soft_nonlinear_hs_differentiable hR M w e h probe q).comp
        (by fun_prop : Differentiable ℂ (fun y : ℂ => (x, y))))).const_add 1
  have he (x : ℂ) : deriv (softActualModeMatrix hR M w e h probe q s x) 0 =
      softModeSection s (deriv
        (fun y : ℂ => softNonlinearHS hR M w e h probe q (x, y)) 0) := by
    have hd := ((soft_nonlinear_hs_differentiable hR M w e h probe q).comp
      (by fun_prop : Differentiable ℂ (fun y : ℂ => (x, y)))) 0
    exact (((softModeSection s).hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).const_add 1).deriv
  have mixed : HasDerivAt
      (fun x : ℂ => deriv (softActualModeMatrix hR M w e h probe q s x) 0) C 0 := by
    simp_rw [he]
    exact (softModeSection s).hasFDerivAt.comp_hasDerivAt 0
      (soft_nonlinear_hs_contact hR M w e h probe q)
  have zero : deriv (softActualModeMatrix hR M w e h probe q s 0) 0 = V := by
    rw [he, (soft_nonlinear_hs_second hR M w e h probe q).deriv]
  exact finite_mixed_relative unit first
    (Eventually.of_forall fun x => second x 0) mixed zero

end UV.WilsonSoft

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Actual Wilson source-jet audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WilsonSoft.soft_nonlinear_hs_first,
    `UV.WilsonSoft.soft_nonlinear_hs_second,
    `UV.WilsonSoft.soft_nonlinear_hs_contact,
    `UV.WilsonSoft.soft_mode_section_apply,
    `UV.WilsonSoft.soft_actual_finite_log_hessian]
  for name in roots do
    unless env.contains name do throwError "Missing actual Wilson source-jet root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved actual Wilson source-jet axiom {dependency}"
  Lean.logInfo m!"Actual Wilson source-jet roots passed: {roots.size}"
  Lean.logInfo m!"Actual Wilson source-jet namespace audit passed: {names.length}"
  Lean.logInfo m!"Actual Wilson source-jet transitive axioms: {state.axioms.toList}"
