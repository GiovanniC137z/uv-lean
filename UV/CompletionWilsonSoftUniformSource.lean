import UV.CompletionWilsonSoftFourierJets
import Lean.Util.CollectAxioms

/-! Uniform complex-source bounds for the actual soft Wilson family.

At fixed physical torus size the two complex source variables range in
an arbitrary closed bidisc. The estimates are uniform in the allowed
readout lengths, the external Fourier label and the carrier cutoff.
They concern the full exponential phase, the full HS matrix and the
prescribed restored first trace. These are the dominating bounds
needed for subsequent history integration and Cauchy differentiation.
-/

noncomputable section
open Matrix MeasureTheory Finset Filter Set
open scoped Topology ComplexConjugate ComplexInnerProductSpace Matrix.Norms.L2Operator
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

private abbrev Slot := FourierSpinSlot

theorem soft_visit_spin_bound (j : Fin 4) {σ h w : ℝ}
    (hs : |σ| = 1) (hh : 1 ≤ h) (hw : 0 ≤ w) :
    ‖wilsonVisitSpin j σ h w‖ ≤ (1 + w) / 2 := by
  have gam : ‖euclideanGamma j‖ = 1 := by
    simpa only [osAxis, diracSlash_single, one_smul, Complex.ofReal_one,
      EuclideanSpace.norm_single, norm_one] using wilson_slash_opnorm (osAxis j).val
  apply (norm_sub_le _ _).trans
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, norm_one,
    gam, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
    hs, abs_of_nonneg hw, abs_of_pos (show 0 < 2 * h by linarith),
    abs_of_pos (by norm_num : 0 < (2 : ℝ))]
  have hb := one_div_le_one_div_of_le (by norm_num : 0 < (2 : ℝ))
    (by linarith only [hh] : 2 ≤ 2 * h)
  linarith

def softUniformLegBound (R M w : ℝ) : ℝ :=
  Real.sqrt (4 * (1 + w) ^ 2 * ∑' k, ‖softPrincipalInverse R M k‖ ^ 2)

theorem soft_uniform_leg_bound_nonneg (R M w : ℝ) : 0 ≤ softUniformLegBound R M w :=
  Real.sqrt_nonneg _

theorem soft_fourier_leg_uniform {R : ℝ} (hR : 1 ≤ R)
    (M : ℝ) {w h σ : ℝ} (hw : 0 ≤ w) (hh : 1 ≤ h) (hs : |σ| = 1)
    (j : Fin 4) (f : WilsonTorusL2) :
    ‖softFourierLeg (softPrincipalInverse R M) (soft_principal_inverse_square hR M)
      j (σ * h / R) (wilsonVisitSpin j σ h w) f‖ ≤ softUniformLegBound R M w * ‖f‖ := by
  apply (soft_fourier_leg_bound _ _ _ _ _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg f)
  apply Real.sqrt_le_sqrt
  unfold softLegSquare
  apply mul_le_mul_of_nonneg_right _ (tsum_nonneg fun _ => sq_nonneg _)
  calc
    (∑ b : Fin 4 × Fin 4, ‖wilsonVisitSpin j σ h w b.1 b.2‖ ^ 2) ≤
        ∑ _ : Fin 4 × Fin 4, ((1 + w) / 2) ^ 2 := by
      apply Finset.sum_le_sum
      intro b _
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((wilson_matrix_entry_le_opnorm _ _ _).trans (soft_visit_spin_bound j hs hh hw)) 2
    _ = 4 * (1 + w) ^ 2 := by norm_num; ring

theorem soft_link_source_bidisc (probe : Fin 4) (q : TorusMode)
    (e : ℝ) (h : Fin 4 → ℝ) (hh : ∀ j, h j ∈ Icc (1 : ℝ) 2)
    (axis : Fin 4) (orientation : Bool) {r : ℝ} (hr : 0 ≤ r)
    (z : ℂ × ℂ) (hz : ‖z.1‖ ≤ r ∧ ‖z.2‖ ≤ r) :
    ‖softLinkSource probe q e h axis orientation z‖ ≤ Real.exp (4 * |e| * r) := by
  by_cases he : axis = probe
  · rw [softLinkSource, if_pos he]
    apply soft_nonlinear_phase_bidisc _ (hh axis) e q hr z hz
    cases orientation <;> norm_num
  · rw [softLinkSource, if_neg he, norm_one]
    exact Real.one_le_exp (by positivity)

theorem soft_nonlinear_hs_uniform {R : ℝ} (hR : 1 ≤ R)
    (M : ℝ) {w : ℝ} (hw : 0 ≤ w) (e : ℝ) (h : Fin 4 → ℝ)
    (hh : ∀ j, h j ∈ Icc (1 : ℝ) 2) (probe : Fin 4) (q : TorusMode)
    {r : ℝ} (hr : 0 ≤ r) (z : ℂ × ℂ) (hz : ‖z.1‖ ≤ r ∧ ‖z.2‖ ≤ r) :
    ‖softNonlinearHS hR M w e h probe q z‖ ≤
      8 * softUniformLegBound R M w * Real.exp (4 * |e| * r) := by
  let B := softUniformLegBound R M w
  let E := Real.exp (4 * |e| * r)
  have fbound (j : Fin 4) (b : Bool) :
      ‖ContinuousMap.toLp 2 normalizedTorusVolume ℂ (softLinkSource probe q e h j b z)‖ ≤ E :=
    (soft_continuous_toLp_norm _).trans (soft_link_source_bidisc probe q e h hh j b hr z hz)
  have term (j : Fin 4) (σ : ℝ) (hσ : |σ| = 1) (b : Bool) :
      ‖softFourierLeg (softPrincipalInverse R M) (soft_principal_inverse_square hR M)
        j (σ * h j / R) (wilsonVisitSpin j σ (h j) w)
          (ContinuousMap.toLp 2 normalizedTorusVolume ℂ (softLinkSource probe q e h j b z))‖ ≤
        B * E :=
    (soft_fourier_leg_uniform hR M hw (hh j).1 hσ j _).trans
      (mul_le_mul_of_nonneg_left (fbound j b) (soft_uniform_leg_bound_nonneg R M w))
  unfold softNonlinearHS
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin 4, (B * E + B * E) := by
      apply Finset.sum_le_sum
      intro j _
      apply (norm_add_le _ _).trans
      apply add_le_add
      · simpa only [one_mul] using term j 1 (by norm_num) true
      · simpa only [neg_one_mul] using term j (-1) (by norm_num) false
    _ = _ := by simp [B, E]; ring

theorem soft_restored_first_trace_uniform {R M w : ℝ}
    (hM : 0 < M) (hw : 0 ≤ w)
    {K : ℝ} (hK : 0 ≤ K)
    (hkernel : ∀ t ∈ Icc (1 : ℝ) 2, |boxKernel R t| ≤ K)
    (e : ℝ) (h : Fin 4 → ℝ) (hh : ∀ j, h j ∈ Icc (1 : ℝ) 2)
    (probe : Fin 4) (q : TorusMode) {r : ℝ} (hr : 0 ≤ r)
    (z : ℂ × ℂ) (hz : ‖z.1‖ ≤ r ∧ ‖z.2‖ ≤ r) :
    ‖softRestoredFirstTrace R M w e h probe q z‖ ≤
      (24 * w * (2 * Real.pi * R) ^ 4 * K / M) * Real.exp (4 * |e| * r) := by
  let scale := w * (2 * Real.pi * R) ^ 4 / M
  let E := Real.exp (4 * |e| * r)
  have hscale : 0 ≤ scale := by dsimp [scale]; positivity
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have bk : |∑ j : Fin 4, boxKernel R (h j)| ≤ 4 * K := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using (Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) =>
      hkernel (h j) (hh j))
  have phase (σ : ℝ) (hσ : |σ| = 1) :
      ‖softPhaseMean (softNonlinearPhase q (softPhaseGenerator σ e (h probe)) z)‖ ≤ E :=
    (soft_phase_mean_bound _).trans (soft_nonlinear_phase_bidisc hσ (hh probe) e q hr z hz)
  have phases : ‖softPhaseMean (softNonlinearPhase q (softPhaseGenerator 1 e (h probe)) z) +
      softPhaseMean (softNonlinearPhase q (softPhaseGenerator (-1) e (h probe)) z) - 2‖ ≤ 4 * E := by
    apply (norm_sub_le _ _).trans
    have hp := norm_add_le
      (softPhaseMean (softNonlinearPhase q (softPhaseGenerator 1 e (h probe)) z))
      (softPhaseMean (softNonlinearPhase q (softPhaseGenerator (-1) e (h probe)) z))
    norm_num only [Complex.norm_ofNat]
    linarith [phase 1 (by norm_num), phase (-1) (by norm_num)]
  have base : ‖(((-4 * scale) * ∑ j : Fin 4, boxKernel R (h j) : ℝ) : ℂ)‖ ≤ 16 * scale * K := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      show |-4 * scale| = 4 * scale by rw [abs_mul, abs_of_nonneg hscale]; norm_num]
    exact (mul_le_mul_of_nonneg_left bk (by positivity)).trans_eq (by ring)
  have coeff : ‖(((-2 * scale) * boxKernel R (h probe) : ℝ) : ℂ)‖ ≤ 2 * scale * K := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      show |-2 * scale| = 2 * scale by rw [abs_mul, abs_of_nonneg hscale]; norm_num]
    exact (mul_le_mul_of_nonneg_left (hkernel (h probe) (hh probe)) (by positivity)).trans_eq (by ring)
  have heq : softRestoredFirstTrace R M w e h probe q z =
      (((-4 * scale) * ∑ j : Fin 4, boxKernel R (h j) : ℝ) : ℂ) +
      (((-2 * scale) * boxKernel R (h probe) : ℝ) : ℂ) *
        (softPhaseMean (softNonlinearPhase q (softPhaseGenerator 1 e (h probe)) z) +
          softPhaseMean (softNonlinearPhase q (softPhaseGenerator (-1) e (h probe)) z) - 2) := by
    unfold softRestoredFirstTrace softRestoredTraceDifference
    congr 2 <;> dsimp [scale] <;> push_cast <;> ring
  rw [heq]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  apply (add_le_add base (mul_le_mul coeff phases (norm_nonneg _) (by positivity))).trans
  have hmul := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 16 * scale * K)
  calc
    _ ≤ 16 * scale * K * E + (2 * scale * K) * (4 * E) :=
      add_le_add (by simpa using hmul) le_rfl
    _ = _ := by dsimp only [scale, E]; ring

open scoped Matrix.Norms.Frobenius in
private theorem soft_hs_section_square (s : Finset Slot) (A : HSKernel Slot) :
    squareSum (hsSection s A) ≤ ‖A‖ ^ 2 := by
  have hb := pow_le_pow_left₀ (norm_nonneg _) (hs_section_norm s A) 2
  rwa [frobenius_square] at hb

theorem soft_restored_cut_norm_bound (s : Finset Slot) (τ : ℂ) (A : HSKernel Slot) :
    ‖restoredCut s (τ, A)‖ ≤ Real.exp (‖τ‖ + ‖A‖ ^ 2 / 2) := by
  rw [restoredCut, norm_mul, Complex.norm_exp, Real.exp_add]
  apply mul_le_mul
  · exact Real.exp_le_exp.mpr ((le_abs_self τ.re).trans (Complex.abs_re_le_norm τ))
  · exact (regularized_det_bound _).trans
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (soft_hs_section_square s A) (by norm_num)))
  · exact norm_nonneg _
  · exact (Real.exp_pos _).le

theorem soft_restored_norm_bound (τ : ℂ) (A : HSKernel Slot) :
    ‖restoredHS (τ, A)‖ ≤ Real.exp (‖τ‖ + ‖A‖ ^ 2 / 2) := by
  rw [restoredHS, norm_mul, Complex.norm_exp, Real.exp_add]
  exact mul_le_mul
    (Real.exp_le_exp.mpr ((le_abs_self τ.re).trans (Complex.abs_re_le_norm τ)))
    (hs_det_bound A) (norm_nonneg _) (Real.exp_pos _).le

/-- A single finite bound controls the actual restored sources on a
complex bidisc, uniformly over all allowed histories and all cutoffs.
The source parameters need not be real and no phase-modulus-one premise
is imposed. -/
theorem soft_nonlinear_weight_bidisc_bound {R M w : ℝ}
    (hR : 1 ≤ R) (hM : 0 < M) (hw : 0 ≤ w) (e : ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ B : ℝ, 0 < B ∧ ∀ (h : Fin 4 → ℝ), (∀ j, h j ∈ Icc (1 : ℝ) 2) →
      ∀ (probe : Fin 4) (q : TorusMode) (z : ℂ × ℂ),
      (‖z.1‖ ≤ r ∧ ‖z.2‖ ≤ r) →
      ‖softNonlinearWeight hR M w e h probe q z‖ ≤ B ∧
        ∀ s : Finset Slot, ‖softNonlinearCutWeight hR M w e h probe q s z‖ ≤ B := by
  obtain ⟨K, hK, hbK⟩ := boxKernel_uniform_upper
  let E := Real.exp (4 * |e| * r)
  let T := (24 * w * (2 * Real.pi * R) ^ 4 * K / M) * E
  let H := 8 * softUniformLegBound R M w * E
  refine ⟨Real.exp (T + H ^ 2 / 2), Real.exp_pos _, ?_⟩
  intro h hh probe q z hz
  have ht : ‖softRestoredFirstTrace R M w e h probe q z‖ ≤ T :=
    soft_restored_first_trace_uniform hM hw hK (fun t ht => hbK hR ht) e h hh probe q hr z hz
  have hhs : ‖softNonlinearHS hR M w e h probe q z‖ ≤ H :=
    soft_nonlinear_hs_uniform hR M hw e h hh probe q hr z hz
  have hbound : Real.exp (‖softRestoredFirstTrace R M w e h probe q z‖ +
      ‖softNonlinearHS hR M w e h probe q z‖ ^ 2 / 2) ≤ Real.exp (T + H ^ 2 / 2) := by
    apply Real.exp_le_exp.mpr
    exact add_le_add ht (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hhs 2) (by norm_num))
  exact ⟨(soft_restored_norm_bound _ _).trans hbound,
    fun s => (soft_restored_cut_norm_bound s _ _).trans hbound⟩

end UV.WilsonSoft

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Uniform Wilson source audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WilsonSoft.soft_visit_spin_bound,
    `UV.WilsonSoft.soft_fourier_leg_uniform,
    `UV.WilsonSoft.soft_link_source_bidisc,
    `UV.WilsonSoft.soft_nonlinear_hs_uniform,
    `UV.WilsonSoft.soft_restored_first_trace_uniform,
    `UV.WilsonSoft.soft_restored_cut_norm_bound,
    `UV.WilsonSoft.soft_restored_norm_bound,
    `UV.WilsonSoft.soft_nonlinear_weight_bidisc_bound]
  for name in roots do
    unless env.contains name do throwError "Missing uniform Wilson source root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved uniform Wilson source axiom {dependency}"
  Lean.logInfo m!"Uniform Wilson source roots passed: {roots.size}"
  Lean.logInfo m!"Uniform Wilson source namespace audit passed: {names.length}"
  Lean.logInfo m!"Uniform Wilson source transitive axioms: {state.axioms.toList}"
