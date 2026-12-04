import UV.CompletionWilsonSoftUniformSource
import UV.WilsonChargeDetLower
import Lean.Util.CollectAxioms

/-! The actual positive zero-field Wilson weight on a physical torus.

The finite source is written as its ordinary determinant times the
prescribed trace correction. Its full-spin zero-field blocks are
invertible by the physical mass estimate. A uniform inverse bound
and the actual HS norm keep the regularized determinant away from zero
when the carrier cutoff is removed. Positivity is obtained from the
literal real sine/cosine Dirac symbol at each retained momentum.
-/

noncomputable section
open Matrix MeasureTheory Finset Filter Set
open scoped Topology ComplexConjugate ComplexInnerProductSpace Matrix.Norms.L2Operator
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

open private phase latticeEnergy from UV.WilsonSoftClosure

private abbrev Slot := FourierSpinSlot

theorem soft_mode_regularized_det (s : Finset TorusMode) (A : HSKernel Slot) :
    regularizedDet (hsSection (spinBox s) A) = regularizedDet (softModeSection s A) := by
  simpa only [sectionDet, hsSection, soft_mode_section_apply, spinCut] using
    spin_det (matrixEntry A) s

/-- The actual finite restored source uses one and the same nonlinear
matrix in its determinant and in its first-trace subtraction. -/
theorem soft_cut_weight_actual_matrix {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode)
    (s : Finset TorusMode) (z : ℂ × ℂ) :
    softNonlinearCutWeight hR M w e h probe q (spinBox s) z =
      Complex.exp (softRestoredFirstTrace R M w e h probe q z -
        (softModeSection s (softNonlinearHS hR M w e h probe q z)).trace) *
      (softActualModeMatrix hR M w e h probe q s z.1 z.2).det := by
  rw [softNonlinearCutWeight, restoredCut]
  change Complex.exp (softRestoredFirstTrace R M w e h probe q z) *
    regularizedDet (hsSection (spinBox s) (softNonlinearHS hR M w e h probe q z)) = _
  rw [soft_mode_regularized_det, regularizedDet, sub_eq_add_neg, Complex.exp_add]
  change _ = _ * (1 + softModeSection s (softNonlinearHS hR M w e h probe q z)).det
  ring

theorem soft_mode_section_square (s : Finset TorusMode) (A : HSKernel Slot) :
    squareSum (softModeSection s A) ≤ ‖A‖ ^ 2 := by
  rw [soft_mode_section_apply, squareSum]
  change (∑ i : Fin 4 × s, ∑ j : Fin 4 × s,
    ‖matrixEntry A (i.1, i.2.val) (j.1, j.2.val)‖ ^ 2) ≤ ‖A‖ ^ 2
  rw [spin_double_sum (fun p : Slot × Slot => ‖matrixEntry A p.1 p.2‖ ^ 2) s]
  have he : (∑' p : Slot × Slot, ‖matrixEntry A p.1 p.2‖ ^ 2) = ‖A‖ ^ 2 := by
    simpa only [matrixEntry, Prod.mk.eta, ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.hasSum_norm (p := 2) (by norm_num) A).tsum_eq
  rw [← he]
  exact (matrix_entry_square A).sum_le_tsum _ fun _ _ => sq_nonneg _

theorem soft_block_diagonal_norm_le {I : Type*} [Fintype I] [DecidableEq I]
    (B : I → DiracMatrix) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ k, ‖B k‖ ≤ C) :
    ‖Matrix.blockDiagonal B‖ ≤ C := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  have act (b : Fin 4) (k : I) :
      (Matrix.toEuclideanCLM (n := Fin 4 × I) (𝕜 := ℂ) (Matrix.blockDiagonal B) x) (b, k) =
        ((B k) *ᵥ (fun c => x (c, k))) b := by
    change (Matrix.blockDiagonal B *ᵥ WithLp.ofLp x) (b, k) = _
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  let y : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 (fun c => x (c, k))
  have hn := ((B k).l2_opNorm_mulVec y).trans
    (mul_le_mul_of_nonneg_right (hb k) (norm_nonneg y))
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hs
  simpa only [act] using hs

theorem soft_free_block_inverse_bound {R M w : ℝ}
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (h : Fin 4 → ℝ) (hh : ∀ j, h j ∈ Icc (1 : ℝ) 2) (k : TorusMode) :
    ‖(softFreeBlock R M w h k)⁻¹‖ ≤ 2 := by
  have hMp : 0 < M := by linarith
  have en : 0 ≤ latticeEnergy R k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha : 0 < referenceLine R k := by unfold referenceLine; positivity
  have hz : 0 < referenceLine R k / M := div_pos ha hMp
  have he := congrArg (fun X : DiracMatrix => ‖X‖) (soft_free_block_physical_inverse (R := R) hw hM h hh k)
  dsimp only at he
  rw [norm_smul, softPrincipalInverse, Complex.norm_real, Real.norm_of_nonneg hz.le] at he
  have hb := (boxLine_bounds (R := R) hMp hw hM h hh k).1
  rw [← he] at hb
  apply (mul_le_mul_iff_right₀ hz).mp
  exact hb.trans_eq (by ring)

theorem soft_actual_zero_inverse_bound {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (e : ℝ) (h : Fin 4 → ℝ) (hh : ∀ j, h j ∈ Icc (1 : ℝ) 2)
    (probe : Fin 4) (q : TorusMode) (s : Finset TorusMode) :
    ‖(softActualModeMatrix hR M w e h probe q s 0 0)⁻¹‖ ≤ 2 := by
  rw [Matrix.nonsing_inv_eq_ringInverse, soft_actual_zero_inverse hR hw hM e h hh probe q s]
  exact soft_block_diagonal_norm_le _ (by norm_num)
    (fun k => soft_free_block_inverse_bound hw hM h hh k.val)

theorem soft_zero_weight_lower {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (e : ℝ) (h : Fin 4 → ℝ) (hh : ∀ j, h j ∈ Icc (1 : ℝ) 2)
    (probe : Fin 4) (q : TorusMode) :
    Real.exp ((softRestoredFirstTrace R M w e h probe q (0, 0)).re -
      (1 / 2 + 2 ^ 2) * ‖softNonlinearHS hR M w e h probe q (0, 0)‖ ^ 2) ≤
      ‖softNonlinearWeight hR M w e h probe q (0, 0)‖ := by
  let A := softNonlinearHS hR M w e h probe q (0, 0)
  let τ := softRestoredFirstTrace R M w e h probe q (0, 0)
  have lim : Tendsto (fun s : Finset TorusMode =>
      softNonlinearCutWeight hR M w e h probe q (spinBox s) (0, 0)) atTop
      (𝓝 (softNonlinearWeight hR M w e h probe q (0, 0))) :=
    restored_cut_joint spin_exhaust tendsto_const_nhds
  apply ge_of_tendsto' lim.norm
  intro s
  have hu : IsUnit (1 + softModeSection s A) :=
    soft_actual_zero_unit hR hw hM e h hh probe q s
  have hi : ‖(1 + softModeSection s A)⁻¹‖ ≤ 2 :=
    soft_actual_zero_inverse_bound hR hw hM e h hh probe q s
  have hl := regularized_det_lower (softModeSection s A) hu (soft_mode_section_square s A) hi
  change Real.exp (τ.re - (1 / 2 + 2 ^ 2) * ‖A‖ ^ 2) ≤
    ‖Complex.exp τ * regularizedDet (hsSection (spinBox s) A)‖
  rw [norm_mul, Complex.norm_exp, soft_mode_regularized_det, sub_eq_add_neg, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by simpa only [neg_mul] using hl) (Real.exp_pos _).le

theorem soft_zero_weight_ne_zero {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (e : ℝ) (h : Fin 4 → ℝ) (hh : ∀ j, h j ∈ Icc (1 : ℝ) 2)
    (probe : Fin 4) (q : TorusMode) :
    softNonlinearWeight hR M w e h probe q (0, 0) ≠ 0 := by
  exact norm_ne_zero_iff.mp (ne_of_gt ((Real.exp_pos _).trans_le
    (soft_zero_weight_lower hR hw hM e h hh probe q)))

private theorem soft_zero_link_symbol (j : Fin 4) (w k h : ℝ) :
    linkMode j w k h 0 0 =
      Complex.I • (((Real.sin (k * h) / h : ℝ) : ℂ) • euclideanGamma j) -
        ((w * Real.cos (k * h) : ℝ) : ℂ) • (1 : DiracMatrix) := by
  unfold linkMode phase
  simp only [pow_zero, mul_one, one_mul, neg_one_mul]
  convert wilson_two_hop_characters j (k * h) h w using 1
  congr 2
  push_cast
  ring

def softZeroSine (R M : ℝ) (h : Fin 4 → ℝ) (k : TorusMode) : DiracMomentum :=
  WithLp.toLp 2 (fun j => (referenceLine R k / M) * Real.sin (((k j : ℝ) / R) * h j) / h j)

def softZeroMass (R M w : ℝ) (h : Fin 4 → ℝ) (k : TorusMode) : ℝ :=
  1 - (referenceLine R k / M) * w * ∑ j, Real.cos (((k j : ℝ) / R) * h j)

theorem soft_free_block_dirac_symbol (R M w : ℝ) (h : Fin 4 → ℝ) (k : TorusMode) :
    softFreeBlock R M w h k = freeDiracSymbol (softZeroMass R M w h k) (softZeroSine R M h k) := by
  simp only [softFreeBlock, boxHop, soft_zero_link_symbol,
    Finset.sum_sub_distrib, Finset.smul_sum, smul_sub, smul_smul,
    freeDiracSymbol, diracSlash, softZeroSine, softZeroMass, PiLp.toLp_apply,
    softPrincipalInverse, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_sum, sub_smul, one_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
  ring_nf
  simp only [mul_comm (R⁻¹) _]
  ring

theorem soft_free_block_det_nonneg (R M w : ℝ) (h : Fin 4 → ℝ) (k : TorusMode) :
    (softFreeBlock R M w h k).det.im = 0 ∧ 0 ≤ (softFreeBlock R M w h k).det.re := by
  rw [soft_free_block_dirac_symbol, freeDiracSymbol_det]
  exact ⟨rfl, sq_nonneg _⟩

theorem soft_free_block_det_pos {R M w : ℝ}
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (h : Fin 4 → ℝ) (hh : ∀ j, h j ∈ Icc (1 : ℝ) 2) (k : TorusMode) :
    0 < (softFreeBlock R M w h k).det.re := by
  have hn := soft_free_block_det_nonneg R M w h k
  have hz : (softFreeBlock R M w h k).det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (soft_free_block_unit hw hM h hh k))
  have hr : (softFreeBlock R M w h k).det.re ≠ 0 := fun he => hz (Complex.ext he hn.1)
  exact lt_of_le_of_ne hn.2 hr.symm

theorem soft_zero_mode_trace_real {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) (s : Finset TorusMode) :
    (softModeSection s (softNonlinearHS hR M w e h probe q (0, 0))).trace.im = 0 := by
  have hg (j : Fin 4) : (euclideanGamma j).trace = 0 := by
    fin_cases j <;> simp [euclideanGamma, Matrix.trace, Matrix.diag, Fin.sum_univ_succ]
  rw [soft_zero_mode_section, Matrix.trace_blockDiagonal]
  simp only [boxHop, soft_zero_link_symbol, Matrix.trace_smul, Matrix.trace_sum,
    Matrix.trace_sub, hg, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, softPrincipalInverse]
  have hcos (k : ℤ) (v : ℝ) :
      (Complex.cos (((k : ℂ) / (R : ℂ)) * (v : ℂ))).im = 0 := by
    exact_mod_cast (Complex.cos_ofReal_im ((k : ℝ) / R * v))
  simp [hcos]

theorem soft_restored_first_trace_zero (R M w e : ℝ) (h : Fin 4 → ℝ)
    (probe : Fin 4) (q : TorusMode) :
    softRestoredFirstTrace R M w e h probe q (0, 0) =
      (((-4 * w * (2 * Real.pi * R) ^ 4 / M) *
        ∑ j : Fin 4, boxKernel R (h j) : ℝ) : ℂ) := by
  norm_num [softRestoredFirstTrace, softRestoredTraceDifference,
    soft_nonlinear_phase_zero, soft_phase_mean_one]

theorem soft_zero_cut_weight_pos {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (e : ℝ) (h : Fin 4 → ℝ) (hh : ∀ j, h j ∈ Icc (1 : ℝ) 2)
    (probe : Fin 4) (q : TorusMode) (s : Finset TorusMode) :
    (softNonlinearCutWeight hR M w e h probe q (spinBox s) (0, 0)).im = 0 ∧
      0 < (softNonlinearCutWeight hR M w e h probe q (spinBox s) (0, 0)).re := by
  let a := softRestoredFirstTrace R M w e h probe q (0, 0) -
    (softModeSection s (softNonlinearHS hR M w e h probe q (0, 0))).trace
  have ai : a.im = 0 := by
    simp only [a, Complex.sub_im, soft_restored_first_trace_zero, Complex.ofReal_im,
      soft_zero_mode_trace_real, sub_zero]
  have ar : a = (a.re : ℂ) := Complex.ext rfl ai
  have dr (k : s) : (softFreeBlock R M w h k.val).det =
      ((softFreeBlock R M w h k.val).det.re : ℂ) :=
    Complex.ext rfl (soft_free_block_det_nonneg R M w h k.val).1
  have dp : 0 < ∏ k : s, (softFreeBlock R M w h k.val).det.re :=
    Finset.prod_pos fun k _ => soft_free_block_det_pos hw hM h hh k.val
  rw [soft_cut_weight_actual_matrix, soft_actual_zero_block_diagonal, Matrix.det_blockDiagonal]
  change (Complex.exp a * ∏ k : s, (softFreeBlock R M w h k.val).det).im = 0 ∧
    0 < (Complex.exp a * ∏ k : s, (softFreeBlock R M w h k.val).det).re
  have prod_eq : (∏ k : s, (softFreeBlock R M w h k.val).det) =
      ((∏ k : s, (softFreeBlock R M w h k.val).det.re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun k _ => dr k
  rw [ar, prod_eq, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  exact ⟨rfl, mul_pos (Real.exp_pos _) dp⟩

theorem soft_zero_weight_positive {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (e : ℝ) (h : Fin 4 → ℝ) (hh : ∀ j, h j ∈ Icc (1 : ℝ) 2)
    (probe : Fin 4) (q : TorusMode) :
    (softNonlinearWeight hR M w e h probe q (0, 0)).im = 0 ∧
      0 < (softNonlinearWeight hR M w e h probe q (0, 0)).re := by
  have lim : Tendsto (fun s : Finset TorusMode =>
      softNonlinearCutWeight hR M w e h probe q (spinBox s) (0, 0)) atTop
      (𝓝 (softNonlinearWeight hR M w e h probe q (0, 0))) :=
    restored_cut_joint spin_exhaust tendsto_const_nhds
  have hi : (softNonlinearWeight hR M w e h probe q (0, 0)).im = 0 := by
    apply tendsto_nhds_unique (Complex.continuous_im.tendsto _ |>.comp lim)
    change Tendsto (fun s : Finset TorusMode => (softNonlinearCutWeight hR M w e h probe q (spinBox s) (0,0)).im) _ _
    simpa only [fun s => (soft_zero_cut_weight_pos hR hw hM e h hh probe q s).1] using
      (tendsto_const_nhds : Tendsto (fun _ : Finset TorusMode => (0 : ℝ)) atTop (𝓝 0))
  have hr : 0 ≤ (softNonlinearWeight hR M w e h probe q (0, 0)).re :=
    ge_of_tendsto' (Complex.continuous_re.tendsto _ |>.comp lim)
      (fun s => (soft_zero_cut_weight_pos hR hw hM e h hh probe q s).2.le)
  have hn : (softNonlinearWeight hR M w e h probe q (0, 0)).re ≠ 0 := fun he =>
    soft_zero_weight_ne_zero hR hw hM e h hh probe q (Complex.ext he hi)
  exact ⟨hi, lt_of_le_of_ne hr hn.symm⟩

end UV.WilsonSoft

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Wilson zero-weight audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WilsonSoft.soft_mode_regularized_det,
    `UV.WilsonSoft.soft_cut_weight_actual_matrix,
    `UV.WilsonSoft.soft_mode_section_square,
    `UV.WilsonSoft.soft_block_diagonal_norm_le,
    `UV.WilsonSoft.soft_free_block_inverse_bound,
    `UV.WilsonSoft.soft_actual_zero_inverse_bound,
    `UV.WilsonSoft.soft_zero_weight_lower,
    `UV.WilsonSoft.soft_zero_weight_ne_zero,
    `UV.WilsonSoft.soft_free_block_dirac_symbol,
    `UV.WilsonSoft.soft_free_block_det_pos,
    `UV.WilsonSoft.soft_zero_cut_weight_pos,
    `UV.WilsonSoft.soft_zero_weight_positive]
  for name in roots do
    unless env.contains name do throwError "Missing Wilson zero-weight root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Wilson zero-weight axiom {dependency}"
  Lean.logInfo m!"Wilson zero-weight roots passed: {roots.size}"
  Lean.logInfo m!"Wilson zero-weight namespace audit passed: {names.length}"
  Lean.logInfo m!"Wilson zero-weight transitive axioms: {state.axioms.toList}"
