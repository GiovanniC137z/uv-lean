import UV.CompletionWilsonSoftNonlinearPhase
import Lean.Util.CollectAxioms

/-! The actual two-source Wilson matrix in Hilbert--Schmidt norm.

The inverse principal multiplier is a_R(k)/M on the complete physical
momentum lattice k/R. Each full nonlinear phase is followed by the
translation σh_j/R, with the original spin matrix at length h_j. A
bounded linear Fourier insertion carries the continuous phase into
the joint row-column square-summable matrix. Thus complex source
continuity is a statement about the actual infinite matrix, not
entrywise continuity alone.
-/

noncomputable section
open Matrix MeasureTheory Finset Filter Set
open scoped Topology ComplexConjugate ComplexInnerProductSpace Matrix.Norms.L2Operator
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

private abbrev Slot := FourierSpinSlot

private def softTransferEquiv : Slot × Slot ≃
    (Fin 4 × Fin 4) × (TorusMode × TorusMode) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.1.2 - p.2.2))
  invFun z := ((z.1.1, z.2.1), (z.1.2, z.2.1 - z.2.2))
  left_inv p := by simp
  right_inv p := by simp

def softLegEntry (a : TorusMode → ℂ) (j : Fin 4) (t : ℝ)
    (D : DiracMatrix) (f : WilsonTorusL2) (p : Slot × Slot) : ℂ :=
  a p.1.2 * (hopElement p.1.2 p.2.2 j t f * D p.1.1 p.2.1)

def softLegSquare (a : TorusMode → ℂ) (D : DiracMatrix) : ℝ :=
  (∑ b : Fin 4 × Fin 4, ‖D b.1 b.2‖ ^ 2) * ∑' k, ‖a k‖ ^ 2

set_option maxHeartbeats 2000000 in
private theorem soft_leg_square (a : TorusMode → ℂ)
    (ha : Summable (fun k => ‖a k‖ ^ 2)) (j : Fin 4) (t : ℝ)
    (D : DiracMatrix) (f : WilsonTorusL2) :
    HasSum (fun p => ‖softLegEntry a j t D f p‖ ^ 2)
      (softLegSquare a D * ‖f‖ ^ 2) := by
  let S (b : Fin 4 × Fin 4) := ‖D b.1 b.2‖ ^ 2
  let P (k : TorusMode) := ‖a k‖ ^ 2
  let G (l : TorusMode) := ‖wilsonFourierBasis.repr f l‖ ^ 2
  have gs : HasSum G (‖f‖ ^ 2) := by
    simpa [G] using lp.hasSum_norm (p := 2) (by norm_num) (wilsonFourierBasis.repr f)
  have sg := ha.mul_of_nonneg gs.summable (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  have pg := ha.tsum_mul_tsum gs.summable sg
  let B := fun z : (Fin 4 × Fin 4) × (TorusMode × TorusMode) =>
    S z.1 * (P z.2.1 * G z.2.2)
  have sb : Summable B := (hasSum_fintype S).summable.mul_of_nonneg sg
    (fun _ => sq_nonneg _) (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have bs : HasSum B (softLegSquare a D * ‖f‖ ^ 2) := by
    convert sb.hasSum using 1
    rw [← (hasSum_fintype S).summable.tsum_mul_tsum sg sb,
      ← pg, gs.tsum_eq, tsum_fintype]
    exact mul_assoc _ _ _
  apply (softTransferEquiv.hasSum_iff.mpr bs).congr_fun
  intro p
  have hp : ‖Complex.exp ((((p.2.2 j : ℝ) * t : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    simp [Complex.norm_exp]
  simp only [B, S, P, G, Function.comp_apply, softTransferEquiv, Equiv.coe_fn_mk,
    softLegEntry, hopElement, norm_mul, hp, one_mul, mul_pow,
    wilsonFourierBasis.repr_apply_apply, wilson_basis_mode]
  ring

/-- A square-summable outgoing inverse multiplier makes the literal
translated Fourier phase a bounded linear map into the full HS matrix. -/
def softFourierLeg (a : TorusMode → ℂ) (ha : Summable (fun k => ‖a k‖ ^ 2))
    (j : Fin 4) (t : ℝ) (D : DiracMatrix) : WilsonTorusL2 →L[ℂ] HSKernel Slot :=
  let T : WilsonTorusL2 →ₗ[ℂ] HSKernel Slot := {
    toFun := fun f => ⟨softLegEntry a j t D f,
      memℓp_gen (by simpa using (soft_leg_square a ha j t D f).summable)⟩
    map_add' := fun f g => by
      ext p
      change softLegEntry a j t D (f + g) p =
        softLegEntry a j t D f p + softLegEntry a j t D g p
      simp only [softLegEntry, hopElement, inner_add_right]
      ring
    map_smul' := fun c f => by
      ext p
      change softLegEntry a j t D (c • f) p = c * softLegEntry a j t D f p
      simp only [softLegEntry, hopElement, inner_smul_right]
      ring }
  T.mkContinuous (Real.sqrt (softLegSquare a D)) fun f => by
    apply (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (by unfold softLegSquare; positivity)]
    have he := (lp.hasSum_norm (p := 2) (by norm_num) (T f)).unique
      (by simpa using soft_leg_square a ha j t D f)
    simpa using he.le

theorem soft_fourier_leg_entry (a : TorusMode → ℂ)
    (ha : Summable (fun k => ‖a k‖ ^ 2)) (j : Fin 4) (t : ℝ)
    (D : DiracMatrix) (f : WilsonTorusL2) (p : Slot × Slot) :
    softFourierLeg a ha j t D f p = softLegEntry a j t D f p := rfl

theorem soft_fourier_leg_bound (a : TorusMode → ℂ)
    (ha : Summable (fun k => ‖a k‖ ^ 2)) (j : Fin 4) (t : ℝ)
    (D : DiracMatrix) (f : WilsonTorusL2) :
    ‖softFourierLeg a ha j t D f‖ ≤ Real.sqrt (softLegSquare a D) * ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by unfold softLegSquare; positivity)]
  have he := (lp.hasSum_norm (p := 2) (by norm_num) (softFourierLeg a ha j t D f)).unique
    (by simpa [soft_fourier_leg_entry] using soft_leg_square a ha j t D f)
  simpa using he.le

def softPrincipalInverse (R M : ℝ) (k : TorusMode) : ℂ := (referenceLine R k / M : ℝ)

theorem soft_principal_inverse_square {R : ℝ} (hR : 1 ≤ R) (M : ℝ) :
    Summable (fun k => ‖softPrincipalInverse R M k‖ ^ 2) := by
  obtain ⟨_, _, hb⟩ := reference_exchange_budget
  have hs : Summable (fun k => referenceLine R k ^ 2) := by
    simpa only [add_zero, pow_two] using (hb hR 0).1
  simpa only [softPrincipalInverse, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, div_pow] using hs.div_const (M ^ 2)

def softLinkSource (probe : Fin 4) (q : TorusMode) (e : ℝ) (h : Fin 4 → ℝ)
    (axis : Fin 4) (orientation : Bool) (z : ℂ × ℂ) : SoftPhaseSpace :=
  if axis = probe then
    softNonlinearPhase q (softPhaseGenerator (if orientation then 1 else -1) e (h axis)) z
  else 1

theorem soft_link_source_differentiable (probe : Fin 4) (q : TorusMode)
    (e : ℝ) (h : Fin 4 → ℝ) (axis : Fin 4) (orientation : Bool) :
    Differentiable ℂ (softLinkSource probe q e h axis orientation) := by
  unfold softLinkSource
  by_cases he : axis = probe
  · simpa only [if_pos he] using soft_nonlinear_phase_differentiable q
      (softPhaseGenerator (if orientation then 1 else -1) e (h axis))
  · simp only [if_neg he]
    exact differentiable_const _

theorem soft_link_source_contDiff (probe : Fin 4) (q : TorusMode)
    (e : ℝ) (h : Fin 4 → ℝ) (axis : Fin 4) (orientation : Bool) :
    ContDiff ℂ (⊤ : ℕ∞) (softLinkSource probe q e h axis orientation) := by
  unfold softLinkSource
  by_cases he : axis = probe
  · simpa only [if_pos he] using soft_nonlinear_phase_contDiff q
      (softPhaseGenerator (if orientation then 1 else -1) e (h axis))
  · simp only [if_neg he]
    exact contDiff_const

theorem soft_link_source_zero (probe : Fin 4) (q : TorusMode)
    (e : ℝ) (h : Fin 4 → ℝ) (axis : Fin 4) (orientation : Bool) :
    softLinkSource probe q e h axis orientation (0, 0) = 1 := by
  unfold softLinkSource
  split_ifs <;> simp only [soft_nonlinear_phase_zero]

/-- The ordinary g=1 Wilson inverse-principal hopping matrix on the
whole Fourier lattice, with the actual exponential on the probed axis. -/
def softNonlinearHS {R : ℝ} (hR : 1 ≤ R) (M w e : ℝ) (h : Fin 4 → ℝ)
    (probe : Fin 4) (q : TorusMode) (z : ℂ × ℂ) : HSKernel Slot :=
  ∑ axis : Fin 4,
    (softFourierLeg (softPrincipalInverse R M) (soft_principal_inverse_square hR M)
      axis (h axis / R) (wilsonVisitSpin axis 1 (h axis) w)
        (ContinuousMap.toLp 2 normalizedTorusVolume ℂ (softLinkSource probe q e h axis true z)) +
    softFourierLeg (softPrincipalInverse R M) (soft_principal_inverse_square hR M)
      axis (-(h axis) / R) (wilsonVisitSpin axis (-1) (h axis) w)
        (ContinuousMap.toLp 2 normalizedTorusVolume ℂ (softLinkSource probe q e h axis false z)))

theorem soft_nonlinear_hs_differentiable {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) :
    Differentiable ℂ (softNonlinearHS hR M w e h probe q) := by
  apply Differentiable.fun_sum
  intro axis _
  apply Differentiable.add
  · exact (softFourierLeg _ _ axis _ _).differentiable.comp
      ((ContinuousMap.toLp 2 normalizedTorusVolume ℂ : SoftPhaseSpace →L[ℂ] WilsonTorusL2).differentiable.comp
        (soft_link_source_differentiable probe q e h axis true))
  · exact (softFourierLeg _ _ axis _ _).differentiable.comp
      ((ContinuousMap.toLp 2 normalizedTorusVolume ℂ : SoftPhaseSpace →L[ℂ] WilsonTorusL2).differentiable.comp
        (soft_link_source_differentiable probe q e h axis false))

theorem soft_nonlinear_hs_contDiff {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) :
    ContDiff ℂ (⊤ : ℕ∞) (softNonlinearHS hR M w e h probe q) := by
  apply ContDiff.sum
  intro axis _
  apply ContDiff.add
  · exact (softFourierLeg _ _ axis _ _).contDiff.comp
      ((ContinuousMap.toLp 2 normalizedTorusVolume ℂ : SoftPhaseSpace →L[ℂ] WilsonTorusL2).contDiff.comp
        (soft_link_source_contDiff probe q e h axis true))
  · exact (softFourierLeg _ _ axis _ _).contDiff.comp
      ((ContinuousMap.toLp 2 normalizedTorusVolume ℂ : SoftPhaseSpace →L[ℂ] WilsonTorusL2).contDiff.comp
        (soft_link_source_contDiff probe q e h axis false))

theorem soft_nonlinear_hs_entry {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode)
    (z : ℂ × ℂ) (i k : Slot) :
    matrixEntry (softNonlinearHS hR M w e h probe q z) i k =
      softPrincipalInverse R M i.2 * ∑ axis : Fin 4,
        (hopElement i.2 k.2 axis (h axis / R)
          (ContinuousMap.toLp 2 normalizedTorusVolume ℂ (softLinkSource probe q e h axis true z)) *
            wilsonVisitSpin axis 1 (h axis) w i.1 k.1 +
        hopElement i.2 k.2 axis (-(h axis) / R)
          (ContinuousMap.toLp 2 normalizedTorusVolume ℂ (softLinkSource probe q e h axis false z)) *
            wilsonVisitSpin axis (-1) (h axis) w i.1 k.1) := by
  simp only [matrixEntry, softNonlinearHS, lp.coeFn_sum, Finset.sum_apply,
    lp.coeFn_add, Pi.add_apply, soft_fourier_leg_entry, softLegEntry,
    Finset.mul_sum, mul_add]

/-- Every finite Fourier section belongs to the same nonlinear family;
its determinant converges locally uniformly in both complex sources. -/
theorem soft_nonlinear_regularized_sections {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) :
    TendstoLocallyUniformlyOn
      (fun (s : Finset Slot) z => regularizedDet
        (hsSection s (softNonlinearHS hR M w e h probe q z)))
      (fun z => hsDet (softNonlinearHS hR M w e h probe q z)) atTop univ :=
  hs_locally_uniform (soft_nonlinear_hs_differentiable hR M w e h probe q).continuous.continuousOn

end UV.WilsonSoft

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Nonlinear Wilson HS family audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WilsonSoft.soft_fourier_leg_entry,
    `UV.WilsonSoft.soft_fourier_leg_bound,
    `UV.WilsonSoft.soft_principal_inverse_square,
    `UV.WilsonSoft.soft_link_source_differentiable,
    `UV.WilsonSoft.soft_link_source_contDiff,
    `UV.WilsonSoft.soft_link_source_zero,
    `UV.WilsonSoft.soft_nonlinear_hs_differentiable,
    `UV.WilsonSoft.soft_nonlinear_hs_contDiff,
    `UV.WilsonSoft.soft_nonlinear_hs_entry,
    `UV.WilsonSoft.soft_nonlinear_regularized_sections]
  for name in roots do
    unless env.contains name do throwError "Missing nonlinear Wilson HS family root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved nonlinear Wilson HS family axiom {dependency}"
  Lean.logInfo m!"Nonlinear Wilson HS family roots passed: {roots.size}"
  Lean.logInfo m!"Nonlinear Wilson HS family namespace audit passed: {names.length}"
  Lean.logInfo m!"Nonlinear Wilson HS family transitive axioms: {state.axioms.toList}"
