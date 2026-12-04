import UV.CompletionWilsonSoftNonlinearFamily
import UV.WilsonChargeSmoothFredholm
import Lean.Util.CollectAxioms

/-! Cutoff differentiation of the full nonlinear Wilson source.

The restored first trace and the Hilbert--Schmidt matrix use the same
physical torus, link lengths and two-source exponential. The ordinary
Fredholm construction gives locally uniform convergence in the two
complex amplitudes. Cauchy's formula then passes the mixed derivative
of these actual finite sources to their actual infinite source.

This module does not identify that derivative with the routed Hessian
by assuming a Taylor matrix. The remaining trace calculation must use
the genuine source derivatives and the physical zero-field inverse.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

private abbrev Slot := FourierSpinSlot

def softRestoredFirstTrace (R M w e : ℝ) (h : Fin 4 → ℝ)
    (probe : Fin 4) (q : TorusMode) (z : ℂ × ℂ) : ℂ :=
  (((-4 * w * (2 * Real.pi * R) ^ 4 / M) *
    ∑ axis : Fin 4, boxKernel R (h axis) : ℝ) : ℂ) +
  softRestoredTraceDifference R M w e (h probe) q z

def softRestoredSource {R : ℝ} (hR : 1 ≤ R) (M w e : ℝ) (h : Fin 4 → ℝ)
    (probe : Fin 4) (q : TorusMode) (z : ℂ × ℂ) : TraceKernel Slot :=
  (softRestoredFirstTrace R M w e h probe q z,
    softNonlinearHS hR M w e h probe q z)

def softNonlinearWeight {R : ℝ} (hR : 1 ≤ R) (M w e : ℝ) (h : Fin 4 → ℝ)
    (probe : Fin 4) (q : TorusMode) (z : ℂ × ℂ) : ℂ :=
  restoredHS (softRestoredSource hR M w e h probe q z)

def softNonlinearCutWeight {R : ℝ} (hR : 1 ≤ R) (M w e : ℝ) (h : Fin 4 → ℝ)
    (probe : Fin 4) (q : TorusMode) (s : Finset Slot) (z : ℂ × ℂ) : ℂ :=
  restoredCut s (softRestoredSource hR M w e h probe q z)

theorem soft_restored_first_trace_contDiff (R M w e : ℝ) (h : Fin 4 → ℝ)
    (probe : Fin 4) (q : TorusMode) :
    ContDiff ℂ (⊤ : ℕ∞) (softRestoredFirstTrace R M w e h probe q) := by
  unfold softRestoredFirstTrace softRestoredTraceDifference
  apply ContDiff.add contDiff_const
  apply ContDiff.mul contDiff_const
  apply ContDiff.sub _ contDiff_const
  exact (softPhaseMean.contDiff.comp
    (soft_nonlinear_phase_contDiff q (softPhaseGenerator 1 e (h probe)))).add
      (softPhaseMean.contDiff.comp
        (soft_nonlinear_phase_contDiff q (softPhaseGenerator (-1) e (h probe))))

theorem soft_restored_source_contDiff {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) :
    ContDiff ℂ (⊤ : ℕ∞) (softRestoredSource hR M w e h probe q) :=
  (soft_restored_first_trace_contDiff R M w e h probe q).prodMk
    (soft_nonlinear_hs_contDiff hR M w e h probe q)

theorem soft_nonlinear_cut_weight_contDiff {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) (s : Finset Slot) :
    ContDiff ℂ (⊤ : ℕ∞) (softNonlinearCutWeight hR M w e h probe q s) :=
  (cut_regular s).comp (soft_restored_source_contDiff hR M w e h probe q)

/-- Both the restored first trace and the whole nonlinear HS source
vary in this local-uniform finite-section limit. -/
theorem soft_nonlinear_restored_sections {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) :
    TendstoLocallyUniformlyOn
      (softNonlinearCutWeight hR M w e h probe q)
      (softNonlinearWeight hR M w e h probe q) atTop univ := by
  have hc := (soft_restored_source_contDiff hR M w e h probe q).continuous
  apply locally_uniform_of_joint
  · intro z _
    exact restored_cut_joint tendsto_id tendsto_const_nhds
  · intro z _
    rw [nhdsWithin_univ]
    exact restored_cut_joint tendsto_fst (hc.continuousAt.tendsto.comp tendsto_snd)

private theorem soft_partial_holomorphic {F : ℂ × ℂ → ℂ}
    (hF : ContDiff ℂ 2 F) (y : ℂ) :
    Differentiable ℂ (fun x : ℂ => deriv (fun v : ℂ => F (x, v)) y) := by
  have hd : ContDiff ℂ 1
      (fun x : ℂ => fderiv ℂ (fun v : ℂ => F (x, v)) y (1 : ℂ)) :=
    hF.fderiv_apply (f := fun x v : ℂ => F (x, v))
      (g := fun _ : ℂ => y) (k := fun _ : ℂ => (1 : ℂ))
      contDiff_const contDiff_const (by norm_num)
  simpa only [fderiv_deriv] using hd.differentiable (by norm_num)

/-- The actual two-source mixed derivative commutes with removing
the Fourier sections; no statement about a surrogate polynomial is used. -/
theorem soft_nonlinear_mixed_sections {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) (x y : ℂ) :
    Tendsto (fun s : Finset Slot => deriv (fun u : ℂ => deriv
      (fun v : ℂ => softNonlinearCutWeight hR M w e h probe q s (u, v)) y) x)
      atTop (𝓝 (deriv (fun u : ℂ => deriv
        (fun v : ℂ => softNonlinearWeight hR M w e h probe q (u, v)) y) x)) := by
  apply mixed_derivative_sections isOpen_univ isOpen_univ
    (by simpa only [univ_prod_univ] using
      soft_nonlinear_restored_sections hR M w e h probe q)
  · intro s u _
    exact (((soft_nonlinear_cut_weight_contDiff hR M w e h probe q s).differentiable
      (by decide)).comp (by fun_prop : Differentiable ℂ (fun v : ℂ => (u, v)))).differentiableOn
  · intro s v _
    exact (soft_partial_holomorphic
      (contDiff_infty.mp (soft_nonlinear_cut_weight_contDiff hR M w e h probe q s) 2)
      v).differentiableOn
  · exact mem_univ x
  · exact mem_univ y

/-- Full four-spin mode cutoffs are cofinal in all Fourier-spin
sections, so the same derivative limit uses the physical carrier cutoff. -/
theorem soft_nonlinear_mixed_mode_sections {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) (x y : ℂ) :
    Tendsto (fun s : Finset TorusMode => deriv (fun u : ℂ => deriv
      (fun v : ℂ => softNonlinearCutWeight hR M w e h probe q (spinBox s) (u, v)) y) x)
      atTop (𝓝 (deriv (fun u : ℂ => deriv
        (fun v : ℂ => softNonlinearWeight hR M w e h probe q (u, v)) y) x)) :=
  (soft_nonlinear_mixed_sections hR M w e h probe q x y).comp spin_exhaust

end UV.WilsonSoft

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Restored nonlinear Wilson source audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WilsonSoft.soft_restored_first_trace_contDiff,
    `UV.WilsonSoft.soft_restored_source_contDiff,
    `UV.WilsonSoft.soft_nonlinear_cut_weight_contDiff,
    `UV.WilsonSoft.soft_nonlinear_restored_sections,
    `UV.WilsonSoft.soft_nonlinear_mixed_sections,
    `UV.WilsonSoft.soft_nonlinear_mixed_mode_sections]
  for name in roots do
    unless env.contains name do throwError "Missing restored nonlinear Wilson source root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved restored nonlinear Wilson source axiom {dependency}"
  Lean.logInfo m!"Restored nonlinear Wilson source roots passed: {roots.size}"
  Lean.logInfo m!"Restored nonlinear Wilson source namespace audit passed: {names.length}"
  Lean.logInfo m!"Restored nonlinear Wilson source transitive axioms: {state.axioms.toList}"
