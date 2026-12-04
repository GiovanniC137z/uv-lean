import UV.WilsonChargeFourierMarks
import UV.WilsonSoftClosure
import Mathlib.Analysis.SpecialFunctions.Exponential
import Lean.Util.CollectAxioms

/-! The actual nonlinear transverse Wilson phase with two complex sources.

The compact coordinate is x/R on the reference torus. A physical link of
length h translates that coordinate by h/R, while its photon integral
retains the physical length h. For q_j = 0 the entire plane wave is
constant along that interval. The phase below is its full exponential,
not a polynomial with prescribed first and second derivatives.

The exponential is first formed in C(Torus,ℂ). Its derivatives therefore
hold in the uniform norm, and every bounded Fourier or Hilbert--Schmidt
insertion map may be composed with them. The restored first trace uses
the already constructed off-diagonal kernel at the same physical R and h.
-/

noncomputable section
open MeasureTheory Filter Set Matrix
open scoped Topology ComplexConjugate
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open UV.ContinueCurvatureModes

namespace UV.WilsonSoft

abbrev SoftPhaseSpace := C(Torus, ℂ)

theorem soft_character_zero : torusCharacter 0 = (1 : SoftPhaseSpace) := by
  ext x
  simp [torusCharacter]

theorem soft_character_pair (q : TorusMode) :
    torusCharacter q * torusCharacter (-q) = (1 : SoftPhaseSpace) := by
  ext x
  change torusCharacter q x * torusCharacter (-q) x = 1
  rw [← torusCharacter_add, add_neg_cancel, soft_character_zero]
  rfl

def softPhaseGenerator (σ e h : ℝ) : ℂ := -Complex.I * (σ : ℂ) * e * h

def softNonlinearPhase (q : TorusMode) (c : ℂ) (z : ℂ × ℂ) : SoftPhaseSpace :=
  NormedSpace.exp ℂ
    (z.1 • (c • torusCharacter q) + z.2 • (c • torusCharacter (-q)))

/-- The complete straight-link exponential, evaluated at the original
spatial coordinate, with both Fourier amplitudes in the same phase. -/
theorem soft_nonlinear_phase_apply (q : TorusMode) (c : ℂ) (z : ℂ × ℂ) (x : Torus) :
    softNonlinearPhase q c z x =
      Complex.exp (c * (z.1 * torusCharacter q x + z.2 * torusCharacter (-q) x)) := by
  have he := NormedSpace.map_exp ℂ (ContinuousMap.evalAlgHom ℂ ℂ x)
    (ContinuousMap.evalCLM (R := ℂ) x).continuous
    (z.1 • (c • torusCharacter q) + z.2 • (c • torusCharacter (-q)))
  change softNonlinearPhase q c z x = NormedSpace.exp ℂ _ at he
  rw [← Complex.exp_eq_exp_ℂ] at he
  exact he.trans (congrArg Complex.exp (by
    change z.1 * (c * torusCharacter q x) + z.2 * (c * torusCharacter (-q) x) = _
    ring))

theorem soft_nonlinear_phase_zero (q : TorusMode) (c : ℂ) :
    softNonlinearPhase q c (0, 0) = 1 := by
  simp only [softNonlinearPhase, zero_smul, zero_add, NormedSpace.exp_zero]

theorem soft_nonlinear_phase_continuous (q : TorusMode) (c : ℂ) :
    Continuous (softNonlinearPhase q c) := by
  unfold softNonlinearPhase
  fun_prop

theorem soft_nonlinear_phase_differentiable (q : TorusMode) (c : ℂ) :
    Differentiable ℂ (softNonlinearPhase q c) := by
  have hg : Differentiable ℂ (fun z : ℂ × ℂ =>
      z.1 • (c • torusCharacter q) + z.2 • (c • torusCharacter (-q))) := by
    fun_prop
  intro z
  exact (NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt.comp z (hg z)

theorem soft_nonlinear_phase_contDiff (q : TorusMode) (c : ℂ) :
    ContDiff ℂ (⊤ : ℕ∞) (softNonlinearPhase q c) := by
  have he : ContDiff ℂ (⊤ : ℕ∞)
      (NormedSpace.exp ℂ : SoftPhaseSpace → SoftPhaseSpace) :=
    contDiff_iff_contDiffAt.mpr fun f => (NormedSpace.exp_analytic (𝕂 := ℂ) f).contDiffAt
  exact he.comp (by
    change ContDiff ℂ (⊤ : ℕ∞) (fun z : ℂ × ℂ =>
      z.1 • (c • torusCharacter q) + z.2 • (c • torusCharacter (-q)))
    fun_prop)

theorem soft_nonlinear_phase_fst (q : TorusMode) (c x y : ℂ) :
    HasDerivAt (fun u : ℂ => softNonlinearPhase q c (u, y))
      (softNonlinearPhase q c (x, y) * (c • torusCharacter q)) x := by
  have hg : HasDerivAt
      (fun u : ℂ => u • (c • torusCharacter q) + y • (c • torusCharacter (-q)))
      (c • torusCharacter q) x := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id x).smul_const (c • torusCharacter q)).add_const
        (y • (c • torusCharacter (-q)))
  have he := (hasFDerivAt_exp (𝕂 := ℂ)
    (𝔸 := SoftPhaseSpace)).comp_hasDerivAt x hg
  simpa only [softNonlinearPhase, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul] using he

theorem soft_nonlinear_phase_snd (q : TorusMode) (c x y : ℂ) :
    HasDerivAt (fun v : ℂ => softNonlinearPhase q c (x, v))
      (softNonlinearPhase q c (x, y) * (c • torusCharacter (-q))) y := by
  have hg : HasDerivAt
      (fun v : ℂ => x • (c • torusCharacter q) + v • (c • torusCharacter (-q)))
      (c • torusCharacter (-q)) y := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id y).smul_const (c • torusCharacter (-q))).const_add
        (x • (c • torusCharacter q))
  have he := (hasFDerivAt_exp (𝕂 := ℂ)
    (𝔸 := SoftPhaseSpace)).comp_hasDerivAt y hg
  simpa only [softNonlinearPhase, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul] using he

/-- Both marks differentiate the same full exponential in the uniform
norm; their opposite characters cancel only after taking the derivative. -/
theorem soft_nonlinear_phase_mixed (q : TorusMode) (c : ℂ) :
    HasDerivAt (fun x : ℂ => deriv (fun y : ℂ => softNonlinearPhase q c (x, y)) 0)
      ((c ^ 2) • (1 : SoftPhaseSpace)) 0 := by
  have he (x : ℂ) : deriv (fun y : ℂ => softNonlinearPhase q c (x, y)) 0 =
      softNonlinearPhase q c (x, 0) * (c • torusCharacter (-q)) :=
    (soft_nonlinear_phase_snd q c x 0).deriv
  simp_rw [he]
  have hd := (soft_nonlinear_phase_fst q c 0 0).mul_const (c • torusCharacter (-q))
  rw [soft_nonlinear_phase_zero, one_mul] at hd
  convert hd using 1
  ext t
  have hp := congrArg (fun f : SoftPhaseSpace => f t) (soft_character_pair q)
  change torusCharacter q t * torusCharacter (-q) t = 1 at hp
  simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply,
    ContinuousMap.one_apply, smul_eq_mul, mul_one]
  calc
    c ^ 2 = c ^ 2 * (torusCharacter q t * torusCharacter (-q) t) := by rw [hp, mul_one]
    _ = _ := by ring

/-- The pointwise exponential bound is uniform over the torus and
supplies a common bound on every compact complex source bidisc. -/
theorem soft_nonlinear_phase_bound (q : TorusMode) (c : ℂ) (z : ℂ × ℂ) :
    ‖softNonlinearPhase q c z‖ ≤ Real.exp (‖c‖ * (‖z.1‖ + ‖z.2‖)) := by
  apply (ContinuousMap.norm_le _ (Real.exp_pos _).le).mpr
  intro t
  rw [soft_nonlinear_phase_apply]
  apply (Complex.norm_exp_le_exp_norm _).trans
  apply Real.exp_le_exp.mpr
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_add_le _ _).trans_eq (by
    simp only [norm_mul, torusCharacter_point_norm, mul_one])

theorem soft_nonlinear_phase_bidisc {σ h : ℝ} (hσ : |σ| = 1)
    (hh : h ∈ Icc (1 : ℝ) 2) (e : ℝ) (q : TorusMode) {r : ℝ} (_hr : 0 ≤ r)
    (z : ℂ × ℂ) (hz : ‖z.1‖ ≤ r ∧ ‖z.2‖ ≤ r) :
    ‖softNonlinearPhase q (softPhaseGenerator σ e h) z‖ ≤ Real.exp (4 * |e| * r) := by
  apply (soft_nonlinear_phase_bound q _ z).trans
  apply Real.exp_le_exp.mpr
  have hc : ‖softPhaseGenerator σ e h‖ ≤ 2 * |e| := by
    simp only [softPhaseGenerator, norm_mul, norm_neg, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, hσ, one_mul,
      abs_of_nonneg (zero_le_one.trans hh.1)]
    nlinarith only [mul_le_mul_of_nonneg_left hh.2 (abs_nonneg e)]
  have hs : ‖z.1‖ + ‖z.2‖ ≤ 2 * r := by linarith [hz.1, hz.2]
  have hb := mul_le_mul hc hs (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg e))
  nlinarith only [hb]

/-- A transverse mode is constant along the complete physical link
after the torus coordinates have been scaled by R. -/
theorem soft_transverse_character_shift (q : TorusMode) (j : Fin 4) (hq : q j = 0)
    (R t : ℝ) (x : Torus) :
    torusCharacter q (x + wilsonAxisDisplacement j (t / R)) = torusCharacter q x := by
  rw [wilson_torus_character_shift]
  simp [hq]

theorem soft_transverse_interval (q : TorusMode) (j : Fin 4) (hq : q j = 0)
    (R h : ℝ) (z : ℂ × ℂ) (x : Torus) :
    (∫ t in (0 : ℝ)..h,
      z.1 * torusCharacter q (x + wilsonAxisDisplacement j (t / R)) +
        z.2 * torusCharacter (-q) (x + wilsonAxisDisplacement j (t / R))) =
      (h : ℂ) * (z.1 * torusCharacter q x + z.2 * torusCharacter (-q) x) := by
  simp_rw [soft_transverse_character_shift q j hq R,
    soft_transverse_character_shift (-q) j (by simp [hq]) R]
  simp only [intervalIntegral.integral_const, sub_zero, Complex.real_smul]

def softPhaseMean : SoftPhaseSpace →L[ℂ] ℂ :=
  (innerSL ℂ (wilsonFourierMode 0)).comp
    (ContinuousMap.toLp 2 normalizedTorusVolume ℂ)

theorem soft_continuous_toLp_norm (f : SoftPhaseSpace) :
    ‖ContinuousMap.toLp 2 normalizedTorusVolume ℂ f‖ ≤ ‖f‖ := by
  have hc : ‖(ContinuousMap.toLp 2 normalizedTorusVolume ℂ :
      SoftPhaseSpace →L[ℂ] WilsonTorusL2)‖ ≤ 1 := by
    simpa only [measureUnivNNReal, measure_univ, ENNReal.toNNReal_one,
      Real.one_rpow, NNReal.coe_one] using
      (ContinuousMap.toLp_norm_le (p := 2) (𝕜 := ℂ) (E := ℂ) normalizedTorusVolume)
  exact ((ContinuousMap.toLp 2 normalizedTorusVolume ℂ).le_opNorm f).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (norm_nonneg f))

theorem soft_phase_mean_bound (f : SoftPhaseSpace) : ‖softPhaseMean f‖ ≤ ‖f‖ := by
  have hi := norm_inner_le_norm (𝕜 := ℂ) (wilsonFourierMode 0)
    (ContinuousMap.toLp 2 normalizedTorusVolume ℂ f)
  rw [wilson_modes_orthonormal.norm_eq_one, one_mul] at hi
  exact hi.trans (soft_continuous_toLp_norm f)

theorem soft_phase_mean_character (q : TorusMode) :
    softPhaseMean (torusCharacter q) = if q = 0 then 1 else 0 := by
  change inner ℂ (wilsonFourierMode 0) (wilsonFourierMode q) = _
  simpa only [eq_comm] using (orthonormal_iff_ite.mp wilson_modes_orthonormal) 0 q

theorem soft_phase_mean_one : softPhaseMean (1 : SoftPhaseSpace) = 1 := by
  rw [← soft_character_zero, soft_phase_mean_character, if_pos rfl]

theorem soft_phase_mean_integral (f : SoftPhaseSpace) :
    softPhaseMean f = ∫ x, f x ∂normalizedTorusVolume := by
  have hc := wilson_basis_coefficient (ContinuousMap.toLp 2 normalizedTorusVolume ℂ f) 0
  rw [wilsonFourierBasis.repr_apply_apply, wilson_basis_mode] at hc
  change softPhaseMean f = _ at hc
  rw [hc]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp (p := 2) (𝕜 := ℂ) normalizedTorusVolume] with x hx
  rw [soft_character_zero, hx]
  simp

theorem soft_phase_mean_first_zero (q : TorusMode) (hq : q ≠ 0) (c : ℂ) :
    HasDerivAt (fun x : ℂ => softPhaseMean (softNonlinearPhase q c (x, 0))) 0 0 := by
  have hd := softPhaseMean.hasFDerivAt.comp_hasDerivAt 0
    (soft_nonlinear_phase_fst q c 0 0)
  simpa only [soft_nonlinear_phase_zero, one_mul, map_smul,
    soft_phase_mean_character, if_neg hq, smul_zero] using hd

theorem soft_phase_mean_mixed (q : TorusMode) (c : ℂ) :
    HasDerivAt (fun x : ℂ => deriv
      (fun y : ℂ => softPhaseMean (softNonlinearPhase q c (x, y))) 0) (c ^ 2) 0 := by
  have he (x : ℂ) : deriv (fun y : ℂ => softPhaseMean (softNonlinearPhase q c (x, y))) 0 =
      softPhaseMean (deriv (fun y : ℂ => softNonlinearPhase q c (x, y)) 0) := by
    rw [(soft_nonlinear_phase_snd q c x 0).deriv]
    exact (softPhaseMean.hasFDerivAt.comp_hasDerivAt 0
      (soft_nonlinear_phase_snd q c x 0)).deriv
  simp_rw [he]
  simpa only [map_smul, soft_phase_mean_one, smul_eq_mul, mul_one] using
    softPhaseMean.hasFDerivAt.comp_hasDerivAt 0 (soft_nonlinear_phase_mixed q c)

/-- The full displaced first-trace difference at the two-source field.
Only the probed axis changes, and both oriented phase means are retained. -/
def softRestoredTraceDifference (R M w e h : ℝ) (q : TorusMode) (z : ℂ × ℂ) : ℂ :=
  ((-2 * w * (2 * Real.pi * R) ^ 4 * boxKernel R h / M : ℝ) : ℂ) *
    (softPhaseMean (softNonlinearPhase q (softPhaseGenerator 1 e h) z) +
      softPhaseMean (softNonlinearPhase q (softPhaseGenerator (-1) e h) z) - 2)

theorem soft_phase_generator_square (σ e h : ℝ) (hσ : σ ^ 2 = 1) :
    softPhaseGenerator σ e h ^ 2 = -((e ^ 2 * h ^ 2 : ℝ) : ℂ) := by
  have hc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  simp only [softPhaseGenerator, mul_pow, neg_sq, Complex.I_sq, hc,
    Complex.ofReal_mul, Complex.ofReal_pow]
  ring

theorem soft_restored_trace_first_zero (R M w e h : ℝ)
    (q : TorusMode) (hq : q ≠ 0) :
    HasDerivAt (fun x : ℂ => softRestoredTraceDifference R M w e h q (x, 0)) 0 0 := by
  simpa only [softRestoredTraceDifference, add_zero, zero_mul, mul_zero] using
    (((soft_phase_mean_first_zero q hq (softPhaseGenerator 1 e h)).add
      (soft_phase_mean_first_zero q hq (softPhaseGenerator (-1) e h))).sub_const 2).const_mul
        (((-2 * w * (2 * Real.pi * R) ^ 4 * boxKernel R h / M : ℝ) : ℂ))

/-- The restored off-diagonal first trace has exactly the principal
contact in the physical soft-mode formula, before division by volume. -/
theorem soft_restored_trace_mixed (R M w e h : ℝ) (q : TorusMode) :
    HasDerivAt (fun x : ℂ => deriv
      (fun y : ℂ => softRestoredTraceDifference R M w e h q (x, y)) 0)
      (((4 * e ^ 2 * w * h ^ 2 * (2 * Real.pi * R) ^ 4 * boxKernel R h / M : ℝ) : ℂ)) 0 := by
  let C : ℂ := ((-2 * w * (2 * Real.pi * R) ^ 4 * boxKernel R h / M : ℝ) : ℂ)
  let f := fun c x y => softPhaseMean (softNonlinearPhase q c (x, y))
  have hd (c x : ℂ) : HasDerivAt (f c x) (deriv (f c x) 0) 0 :=
    (softPhaseMean.hasFDerivAt.comp_hasDerivAt 0
      (soft_nonlinear_phase_snd q c x 0)).differentiableAt.hasDerivAt
  have he (x : ℂ) : deriv (fun y : ℂ => softRestoredTraceDifference R M w e h q (x, y)) 0 =
      C * (deriv (f (softPhaseGenerator 1 e h) x) 0 +
        deriv (f (softPhaseGenerator (-1) e h) x) 0) :=
    ((((hd (softPhaseGenerator 1 e h) x).add
      (hd (softPhaseGenerator (-1) e h) x)).sub_const 2).const_mul C).deriv
  simp_rw [he]
  have hout := ((soft_phase_mean_mixed q (softPhaseGenerator 1 e h)).add
    (soft_phase_mean_mixed q (softPhaseGenerator (-1) e h))).const_mul C
  change HasDerivAt (fun x : ℂ => C *
    (deriv (f (softPhaseGenerator 1 e h) x) 0 +
      deriv (f (softPhaseGenerator (-1) e h) x) 0)) _ 0 at hout
  convert hout using 1
  rw [soft_phase_generator_square 1 e h (by norm_num),
    soft_phase_generator_square (-1) e h (by norm_num)]
  dsimp only [C]
  push_cast
  ring

end UV.WilsonSoft

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Nonlinear Wilson phase audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WilsonSoft.soft_nonlinear_phase_apply,
    `UV.WilsonSoft.soft_nonlinear_phase_differentiable,
    `UV.WilsonSoft.soft_nonlinear_phase_contDiff,
    `UV.WilsonSoft.soft_nonlinear_phase_fst,
    `UV.WilsonSoft.soft_nonlinear_phase_snd,
    `UV.WilsonSoft.soft_nonlinear_phase_mixed,
    `UV.WilsonSoft.soft_nonlinear_phase_bidisc,
    `UV.WilsonSoft.soft_transverse_interval,
    `UV.WilsonSoft.soft_phase_mean_integral,
    `UV.WilsonSoft.soft_continuous_toLp_norm,
    `UV.WilsonSoft.soft_phase_mean_bound,
    `UV.WilsonSoft.soft_phase_mean_first_zero,
    `UV.WilsonSoft.soft_phase_mean_mixed,
    `UV.WilsonSoft.soft_restored_trace_first_zero,
    `UV.WilsonSoft.soft_restored_trace_mixed]
  for name in roots do
    unless env.contains name do throwError "Missing nonlinear Wilson phase root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved nonlinear Wilson phase axiom {dependency}"
  Lean.logInfo m!"Nonlinear Wilson phase roots passed: {roots.size}"
  Lean.logInfo m!"Nonlinear Wilson phase namespace audit passed: {names.length}"
  Lean.logInfo m!"Nonlinear Wilson phase transitive axioms: {state.axioms.toList}"
