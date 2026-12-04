import UV.CompletionWilsonSoftSourceJets
import UV.WilsonSoftDeterminant
import Lean.Util.CollectAxioms

/-! Physical Fourier identification of the nonlinear Wilson source jets.

The character carried by a first variation fixes the actual incoming
momentum. The transverse assumption moves the translation multiplier
to the outgoing momentum without changing it. The zero-field inverse
below is derived from the stated mass bound, and both exchanged marks
retain this inverse. All matrix cutoffs keep every spin at each retained
momentum; an absent shifted momentum is not filled in artificially.
-/

noncomputable section
open Matrix MeasureTheory Finset Filter Set
open scoped Topology ComplexConjugate ComplexInnerProductSpace Matrix.Norms.L2Operator
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

open private phase latticeEnergy from UV.WilsonSoftClosure

private abbrev Slot := FourierSpinSlot

def softShiftedModeSection (s : Finset TorusMode) (q : TorusMode)
    (A : TorusMode → DiracMatrix) : Matrix (Fin 4 × s) (Fin 4 × s) ℂ :=
  fun i k => if k.2.val = i.2.val + q then A i.2.val i.1 k.1 else 0

theorem soft_phase_insertion_character {R : ℝ} (hR : 1 ≤ R)
    (M w : ℝ) (h : Fin 4 → ℝ) (axis : Fin 4) (σ : ℝ)
    (c : ℂ) (transfer : TorusMode) (i k : Slot) :
    matrixEntry (softPhaseInsertion hR M w h axis σ (c • torusCharacter transfer)) i k =
      if i.2 - k.2 = transfer then
        softPrincipalInverse R M i.2 *
          (Complex.exp ((((k.2 axis : ℝ) * (σ * h axis / R) : ℝ) : ℂ) * Complex.I) *
            c * wilsonVisitSpin axis σ (h axis) w i.1 k.1)
      else 0 := by
  change softPrincipalInverse R M i.2 *
    (hopElement i.2 k.2 axis (σ * h axis / R)
      (ContinuousMap.toLp 2 normalizedTorusVolume ℂ (c • torusCharacter transfer)) *
        wilsonVisitSpin axis σ (h axis) w i.1 k.1) = _
  rw [map_smul]
  change softPrincipalInverse R M i.2 *
    (hopElement i.2 k.2 axis (σ * h axis / R) (c • wilsonFourierMode transfer) *
      wilsonVisitSpin axis σ (h axis) w i.1 k.1) = _
  rw [hopElement, inner_smul_right, orthonormal_iff_ite.mp wilson_modes_orthonormal]
  split_ifs <;> simp

/-- Multiplication by the plane-wave character with momentum `transfer`
has column momentum `row - transfer`. This records the sign rather
than choosing the opposite Fourier convention implicitly. -/
theorem soft_mark_mode_section {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (n : ℕ)
    (transfer : TorusMode) (ht : transfer probe = 0) (s : Finset TorusMode) :
    softModeSection s (softHSMark hR M w e h probe n transfer) =
      softShiftedModeSection s (-transfer) (fun k =>
        softPrincipalInverse R M k • linkMode probe w ((k probe : ℝ) / R) (h probe) e n) := by
  rw [soft_mode_section_apply]
  ext i k
  change matrixEntry
    (softPhaseInsertion hR M w h probe 1
      ((softPhaseGenerator 1 e (h probe) ^ n) • torusCharacter transfer) +
    softPhaseInsertion hR M w h probe (-1)
      ((softPhaseGenerator (-1) e (h probe) ^ n) • torusCharacter transfer))
      (i.1, i.2.val) (k.1, k.2.val) = _
  change matrixEntry (softPhaseInsertion hR M w h probe 1
      ((softPhaseGenerator 1 e (h probe) ^ n) • torusCharacter transfer))
        (i.1, i.2.val) (k.1, k.2.val) +
    matrixEntry (softPhaseInsertion hR M w h probe (-1)
      ((softPhaseGenerator (-1) e (h probe) ^ n) • torusCharacter transfer))
        (i.1, i.2.val) (k.1, k.2.val) = _
  simp only [soft_phase_insertion_character]
  have cond : i.2.val - k.2.val = transfer ↔ k.2.val = i.2.val + -transfer := by
    constructor
    · intro he
      calc k.2.val = i.2.val - (i.2.val - k.2.val) := by abel
           _ = i.2.val + -transfer := by rw [he]; rfl
    · intro he
      rw [he]
      abel
  by_cases hk : k.2.val = i.2.val + -transfer
  · have hcoord : k.2.val probe = i.2.val probe := by
      simpa only [Pi.add_apply, Pi.neg_apply, ht, neg_zero, add_zero] using
        congrArg (fun x : TorusMode => x probe) hk
    rw [if_pos (cond.mpr hk), if_pos (cond.mpr hk)]
    simp only [softShiftedModeSection, if_pos hk, Matrix.smul_apply, smul_eq_mul,
      linkMode, softPhaseGenerator, Matrix.add_apply]
    rw [← mul_add]
    have hexp (σ : ℝ) :
        Complex.exp ((((k.2.val probe : ℝ) * (σ * h probe / R) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((σ * ((i.2.val probe : ℝ) / R) * h probe : ℝ) : ℂ) * Complex.I) := by
      rw [hcoord]
      congr 1
      push_cast
      ring
    congr 1
    unfold phase
    rw [hexp 1, hexp (-1)]
  · simp only [if_neg (mt cond.mp hk), softShiftedModeSection, if_neg hk, add_zero]

theorem soft_shifted_mode_zero (s : Finset TorusMode) (A : TorusMode → DiracMatrix) :
    softShiftedModeSection s 0 A = Matrix.blockDiagonal (fun k : s => A k.val) := by
  ext i k
  by_cases he : i.2 = k.2
  · simp [softShiftedModeSection, Matrix.blockDiagonal_apply, he]
  · have hv : k.2.val ≠ i.2.val := fun hval => he (Subtype.ext hval.symm)
    simp [softShiftedModeSection, Matrix.blockDiagonal_apply, he, hv]

private theorem soft_zero_hs_marks {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) :
    softNonlinearHS hR M w e h probe q (0, 0) =
      ∑ axis : Fin 4, softHSMark hR M w 0 h axis 0 0 := by
  simp only [softNonlinearHS, softHSMark, softPhaseInsertion,
    ContinuousLinearMap.comp_apply, soft_link_source_zero, pow_zero, one_smul,
    soft_character_zero, one_mul, neg_one_mul]

theorem soft_zero_mode_section {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) (s : Finset TorusMode) :
    softModeSection s (softNonlinearHS hR M w e h probe q (0, 0)) =
      Matrix.blockDiagonal (fun k : s => softPrincipalInverse R M k.val • boxHop R w h k.val) := by
  rw [soft_zero_hs_marks, map_sum]
  simp_rw [soft_mark_mode_section hR M w 0 h _ 0 0 (by rfl) s,
    neg_zero, soft_shifted_mode_zero]
  ext i k
  by_cases he : i.2 = k.2
  · simp [Matrix.blockDiagonal_apply, he, boxHop, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum]
  · simp [Matrix.sum_apply, Matrix.blockDiagonal_apply, he]

def softFreeBlock (R M w : ℝ) (h : Fin 4 → ℝ) (k : TorusMode) : DiracMatrix :=
  1 + softPrincipalInverse R M k • boxHop R w h k

theorem soft_actual_zero_block_diagonal {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) (s : Finset TorusMode) :
    softActualModeMatrix hR M w e h probe q s 0 0 =
      Matrix.blockDiagonal (fun k : s => softFreeBlock R M w h k.val) := by
  rw [softActualModeMatrix, soft_zero_mode_section, ← Matrix.blockDiagonal_one,
    ← Matrix.blockDiagonal_add]
  rfl

theorem soft_free_block_unit {R M w : ℝ} (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (h : Fin 4 → ℝ) (hh : ∀ i, h i ∈ Icc (1 : ℝ) 2) (k : TorusMode) :
    IsUnit (softFreeBlock R M w h k) := by
  have hMp : 0 < M := by linarith
  have en : 0 ≤ latticeEnergy R k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have apos : 0 < referenceLine R k := by unfold referenceLine; positivity
  have ale : referenceLine R k ≤ 1 := by
    unfold referenceLine
    apply pow_le_one₀ (by positivity)
    exact inv_le_one_of_one_le₀ (by linarith)
  have hop : ‖boxHop R w h k‖ ≤ 4 * (1 + w) := by
    apply (norm_sum_le _ _).trans
    simpa [mul_add] using (Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) =>
      linkMode_bound j hw (hh j) 0 ((k j : ℝ) / R) 0)
  have hb : ‖softPrincipalInverse R M k • boxHop R w h k‖ ≤ 1 / 2 := by
    rw [norm_smul, softPrincipalInverse, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg apos.le hMp.le)]
    apply (mul_le_mul_of_nonneg_left hop (div_nonneg apos.le hMp.le)).trans
    rw [div_mul_eq_mul_div, div_le_iff₀ hMp]
    nlinarith only [hM, mul_le_mul_of_nonneg_right ale (by positivity : 0 ≤ 4 * (1 + w))]
  have hn : ‖-(softPrincipalInverse R M k • boxHop R w h k)‖ < 1 := by
    rw [norm_neg]
    linarith
  simpa only [Units.val_oneSub, sub_neg_eq_add, softFreeBlock] using
    (Units.oneSub (-(softPrincipalInverse R M k • boxHop R w h k)) hn).isUnit

theorem soft_free_block_physical_inverse {R M w : ℝ}
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (h : Fin 4 → ℝ) (hh : ∀ i, h i ∈ Icc (1 : ℝ) 2) (k : TorusMode) :
    softPrincipalInverse R M k • (softFreeBlock R M w h k)⁻¹ = boxLine R M w h k := by
  have hMp : 0 < M := by linarith
  have en : 0 ≤ latticeEnergy R k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have apos : 0 < referenceLine R k := by unfold referenceLine; positivity
  have zm : softPrincipalInverse R M k * ((M / referenceLine R k : ℝ) : ℂ) = 1 := by
    dsimp only [softPrincipalInverse]
    exact_mod_cast (show (referenceLine R k / M) * (M / referenceLine R k) = 1 by
      field_simp [ne_of_gt hMp, ne_of_gt apos])
  have cancel : softFreeBlock R M w h k * (softFreeBlock R M w h k)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (soft_free_block_unit hw hM h hh k))
  have hr : ((((M / referenceLine R k : ℝ) : ℂ) • (1 : DiracMatrix)) + boxHop R w h k) *
      (softPrincipalInverse R M k • (softFreeBlock R M w h k)⁻¹) = 1 := by
    rw [Matrix.mul_smul, ← Matrix.smul_mul, smul_add, smul_smul, zm, one_smul]
    exact cancel
  exact (Matrix.inv_eq_right_inv hr).symm

theorem soft_actual_zero_unit {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (e : ℝ) (h : Fin 4 → ℝ) (hh : ∀ i, h i ∈ Icc (1 : ℝ) 2)
    (probe : Fin 4) (q : TorusMode) (s : Finset TorusMode) :
    IsUnit (softActualModeMatrix hR M w e h probe q s 0 0) := by
  rw [soft_actual_zero_block_diagonal]
  apply Matrix.isUnit_of_right_inverse (B :=
    Matrix.blockDiagonal (fun k : s => (softFreeBlock R M w h k.val)⁻¹))
  rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one]
  congr 1
  funext k
  exact Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (soft_free_block_unit hw hM h hh k.val))

theorem soft_actual_zero_inverse {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (e : ℝ) (h : Fin 4 → ℝ) (hh : ∀ i, h i ∈ Icc (1 : ℝ) 2)
    (probe : Fin 4) (q : TorusMode) (s : Finset TorusMode) :
    Ring.inverse (softActualModeMatrix hR M w e h probe q s 0 0) =
      Matrix.blockDiagonal (fun k : s => (softFreeBlock R M w h k.val)⁻¹) := by
  rw [← Matrix.nonsing_inv_eq_ringInverse]
  apply Matrix.inv_eq_right_inv
  rw [soft_actual_zero_block_diagonal, ← Matrix.blockDiagonal_mul,
    ← Matrix.blockDiagonal_one]
  congr 1
  funext k
  exact Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (soft_free_block_unit hw hM h hh k.val))

theorem soft_block_times_shifted (s : Finset TorusMode) (q : TorusMode)
    (B A : TorusMode → DiracMatrix) :
    Matrix.blockDiagonal (fun k : s => B k.val) * softShiftedModeSection s q A =
      softShiftedModeSection s q (fun k => B k * A k) := by
  ext i k
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases he : k.2.val = i.2.val + q
  · simp [softShiftedModeSection, he, Matrix.mul_apply]
  · simp [softShiftedModeSection, he]

/-- The inverse in each differentiated hop is the full physical
zero-field propagator. It is not replaced by its principal scalar part. -/
theorem soft_actual_dressed_mark {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (e : ℝ) (h : Fin 4 → ℝ) (hh : ∀ i, h i ∈ Icc (1 : ℝ) 2)
    (probe : Fin 4) (q transfer : TorusMode) (ht : transfer probe = 0)
    (n : ℕ) (s : Finset TorusMode) :
    Ring.inverse (softActualModeMatrix hR M w e h probe q s 0 0) *
      softModeSection s (softHSMark hR M w e h probe n transfer) =
      softShiftedModeSection s (-transfer) (fun k =>
        boxLine R M w h k * linkMode probe w ((k probe : ℝ) / R) (h probe) e n) := by
  rw [soft_actual_zero_inverse hR hw hM e h hh probe q s,
    soft_mark_mode_section hR M w e h probe n transfer ht s,
    soft_block_times_shifted s (-transfer) (fun k => (softFreeBlock R M w h k)⁻¹) _]
  congr 1
  funext k
  rw [Matrix.mul_smul, ← Matrix.smul_mul,
    soft_free_block_physical_inverse hw hM h hh k]

theorem soft_shifted_mode_trace (s : Finset TorusMode) (A : TorusMode → DiracMatrix) :
    (softShiftedModeSection s 0 A).trace = ∑ k : s, (A k.val).trace := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type,
    softShiftedModeSection, add_zero]
  exact Finset.sum_comm

theorem soft_shifted_exchange_trace (s : Finset TorusMode) (q : TorusMode)
    (A B : TorusMode → DiracMatrix) :
    (softShiftedModeSection s q A * softShiftedModeSection s (-q) B).trace =
      ∑ k : s, if k.val + q ∈ s then (A k.val * B (k.val + q)).trace else 0 := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k.val + q ∈ s
  · let l : s := ⟨k.val + q, hk⟩
    rw [if_pos hk]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_eq_single l]
    · simp [softShiftedModeSection, l]
    · intro r _ hr
      have hne : r.val ≠ k.val + q := fun he => hr (Subtype.ext he)
      simp [softShiftedModeSection, hne]
    · simp
  · rw [if_neg hk]
    have hne (r : s) : r.val ≠ k.val + q := fun he => hk (he ▸ r.property)
    simp [softShiftedModeSection, hne]

/-- The genuine nonlinear determinant has exactly the routed exchange
and contact at every full-spin carrier cutoff. The reversal between
the character and matrix-shift conventions is removed by cyclicity. -/
theorem soft_actual_finite_physical_hessian {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (e : ℝ) (h : Fin 4 → ℝ) (hh : ∀ i, h i ∈ Icc (1 : ℝ) 2)
    (probe : Fin 4) (q : TorusMode) (hq : q probe = 0) (s : Finset TorusMode) :
    let A := fun k => boxLine R M w h k * linkMode probe w ((k probe : ℝ) / R) (h probe) e 1
    let C := fun k => boxLine R M w h k * linkMode probe w ((k probe : ℝ) / R) (h probe) e 2
    deriv (fun x : ℂ => deriv (fun y : ℂ =>
      -Complex.log ((softActualModeMatrix hR M w e h probe q s x y).det /
        (softActualModeMatrix hR M w e h probe q s 0 0).det)) 0) 0 =
      (∑ k : s, if k.val + q ∈ s then (A k.val * A (k.val + q)).trace else 0) -
        ∑ k : s, (C k.val).trace := by
  intro A C
  rw [soft_actual_finite_log_hessian hR M w e h probe q s
    (soft_actual_zero_unit hR hw hM e h hh probe q s)]
  rw [Matrix.mul_assoc (Ring.inverse _ * _) (Ring.inverse _) _]
  rw [soft_actual_dressed_mark hR hw hM e h hh probe q q hq 1 s,
    soft_actual_dressed_mark hR hw hM e h hh probe q (-q) (by simpa using hq) 1 s,
    soft_actual_dressed_mark hR hw hM e h hh probe q 0 (by rfl) 2 s]
  simp only [neg_neg, neg_zero]
  rw [Matrix.trace_mul_comm (softShiftedModeSection s (-q) A),
    soft_shifted_exchange_trace, soft_shifted_mode_trace]

/-- The existing absolutely convergent exchange and contact-remainder
estimates now apply to the actual nonlinear matrix. The final term
restores precisely the prescribed off-diagonal first trace. -/
theorem soft_actual_matrix_response_limit {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (e : ℝ) (h : Fin 4 → ℝ) (hh : ∀ i, h i ∈ Icc (1 : ℝ) 2)
    (probe : Fin 4) (q : TorusMode) (hq : q probe = 0) :
    Tendsto (fun s : Finset TorusMode =>
      -(4 * e ^ 2 * w * (h probe) ^ 2 / M) * boxKernel R (h probe) +
      ((deriv (fun x : ℂ => deriv (fun y : ℂ =>
        -Complex.log ((softActualModeMatrix hR M w e h probe q s x y).det /
          (softActualModeMatrix hR M w e h probe q s 0 0).det)) 0) 0) +
        ∑ k ∈ s, (((softPrincipalInverse R M k) • (1 : DiracMatrix)) *
          linkMode probe w ((k probe : ℝ) / R) (h probe) e 2).trace).re /
        (2 * Real.pi * R) ^ 4)
      atTop (𝓝 (routedResponse R M w e h probe q)) := by
  have ht := wilson_section_limit hR hw hM e h hh probe q
  dsimp only at ht
  apply ht.congr
  intro s
  rw [finite_section_log_jet,
    soft_actual_finite_physical_hessian hR hw hM e h hh probe q hq s]
  rfl


end UV.WilsonSoft

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Physical Wilson Fourier-jet audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WilsonSoft.soft_phase_insertion_character,
    `UV.WilsonSoft.soft_mark_mode_section,
    `UV.WilsonSoft.soft_zero_mode_section,
    `UV.WilsonSoft.soft_actual_zero_block_diagonal,
    `UV.WilsonSoft.soft_free_block_unit,
    `UV.WilsonSoft.soft_free_block_physical_inverse,
    `UV.WilsonSoft.soft_actual_zero_unit,
    `UV.WilsonSoft.soft_actual_zero_inverse,
    `UV.WilsonSoft.soft_actual_dressed_mark,
    `UV.WilsonSoft.soft_shifted_exchange_trace,
    `UV.WilsonSoft.soft_actual_finite_physical_hessian,
    `UV.WilsonSoft.soft_actual_matrix_response_limit]
  for name in roots do
    unless env.contains name do throwError "Missing physical Wilson Fourier-jet root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved physical Wilson Fourier-jet axiom {dependency}"
  Lean.logInfo m!"Physical Wilson Fourier-jet roots passed: {roots.size}"
  Lean.logInfo m!"Physical Wilson Fourier-jet namespace audit passed: {names.length}"
  Lean.logInfo m!"Physical Wilson Fourier-jet transitive axioms: {state.axioms.toList}"
