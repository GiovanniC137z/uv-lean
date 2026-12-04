import UV.CompletionWilsonSoftHistoryMeasure
import Lean.Util.CollectAxioms

/-! Vanishing one-photon jets of the actual nonlinear Wilson source.

The zero jet follows from a nonzero Fourier transfer on every finite
full-spin carrier, the actual massive inverse, and the restored first
trace. Local uniform convergence then passes it to the infinite
source. Swapping the two actual exponential amplitudes reverses the
Fourier label; this proves the second vanishing jet of the same source.
-/

noncomputable section
open Matrix MeasureTheory Finset Filter Set Metric
open scoped Topology ComplexConjugate ComplexInnerProductSpace Matrix.Norms.L2Operator
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

open private curve_det from UV.WilsonSoftDeterminant

private abbrev Slot := FourierSpinSlot

theorem soft_phase_swap (q : TorusMode) (c x y : ℂ) :
    softNonlinearPhase q c (y, x) = softNonlinearPhase (-q) c (x, y) := by
  simp only [softNonlinearPhase, neg_neg]
  rw [add_comm]

theorem soft_link_source_swap (probe : Fin 4) (q : TorusMode) (e : ℝ)
    (h : Fin 4 → ℝ) (axis : Fin 4) (orientation : Bool) (x y : ℂ) :
    softLinkSource probe q e h axis orientation (y, x) =
      softLinkSource probe (-q) e h axis orientation (x, y) := by
  by_cases ha : axis = probe
  · simp only [softLinkSource, if_pos ha]
    exact soft_phase_swap q _ x y
  · simp only [softLinkSource, if_neg ha]

theorem soft_restored_source_swap {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) (x y : ℂ) :
    softRestoredSource hR M w e h probe q (y, x) =
      softRestoredSource hR M w e h probe (-q) (x, y) := by
  apply Prod.ext
  · simp only [softRestoredSource, softRestoredFirstTrace, softRestoredTraceDifference]
    rw [soft_phase_swap q (softPhaseGenerator 1 e (h probe)) x y,
      soft_phase_swap q (softPhaseGenerator (-1) e (h probe)) x y]
  · simp only [softRestoredSource, softNonlinearHS]
    apply Finset.sum_congr rfl
    intro axis _
    rw [soft_link_source_swap probe q e h axis true x y,
      soft_link_source_swap probe q e h axis false x y]

theorem soft_weight_swap {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) (x y : ℂ) :
    softNonlinearWeight hR M w e h probe q (y, x) =
      softNonlinearWeight hR M w e h probe (-q) (x, y) := by
  exact congrArg restoredHS (soft_restored_source_swap hR M w e h probe q x y)

theorem soft_cut_weight_swap {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode)
    (s : Finset Slot) (x y : ℂ) :
    softNonlinearCutWeight hR M w e h probe q s (y, x) =
      softNonlinearCutWeight hR M w e h probe (-q) s (x, y) := by
  exact congrArg (restoredCut s) (soft_restored_source_swap hR M w e h probe q x y)

theorem soft_shifted_nonzero_trace (s : Finset TorusMode)
    (q : TorusMode) (hq : q ≠ 0) (A : TorusMode → DiracMatrix) :
    (softShiftedModeSection s q A).trace = 0 := by
  have hn (i : Fin 4 × s) : ¬i.2.val = i.2.val + q := by
    intro hi
    have he := congrArg (fun k : TorusMode => k - i.2.val) hi
    have he' : 0 = q := by simpa only [sub_self, add_sub_cancel_left] using he
    exact hq he'.symm
  simp only [Matrix.trace, Matrix.diag, softShiftedModeSection, if_neg (hn _),
    Finset.sum_const_zero]

theorem soft_nonlinear_cut_first_zero {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (e : ℝ) (h : Fin 4 → ℝ) (hh : ∀ j, h j ∈ Icc (1 : ℝ) 2)
    (probe : Fin 4) (q : TorusMode) (hq : q ≠ 0) (ht : q probe = 0)
    (s : Finset TorusMode) :
    HasDerivAt (fun x : ℂ => softNonlinearCutWeight hR M w e h probe q (spinBox s) (x, 0)) 0 0 := by
  let U := softModeSection s (softHSMark hR M w e h probe 1 q)
  have du : HasDerivAt
      (fun x : ℂ => softActualModeMatrix hR M w e h probe q s x 0) U 0 :=
    ((softModeSection s).hasFDerivAt.comp_hasDerivAt 0
      (soft_nonlinear_hs_first hR M w e h probe q)).const_add 1
  have invtrace :
      (Ring.inverse (softActualModeMatrix hR M w e h probe q s 0 0) * U).trace = 0 := by
    rw [soft_actual_dressed_mark hR hw hM e h hh probe q q ht 1 s]
    exact soft_shifted_nonzero_trace s (-q) (neg_ne_zero.mpr hq) _
  have dd : HasDerivAt
      (fun x : ℂ => (softActualModeMatrix hR M w e h probe q s x 0).det) 0 0 := by
    simpa only [invtrace, mul_zero] using
      curve_det du (soft_actual_zero_unit hR hw hM e h hh probe q s)
  have utr : (softModeSection s (softHSMark hR M w e h probe 1 q)).trace = 0 := by
    rw [soft_mark_mode_section hR M w e h probe 1 q ht s]
    exact soft_shifted_nonzero_trace s (-q) (neg_ne_zero.mpr hq) _
  let tr := (Matrix.traceLinearMap (Fin 4 × s) ℂ ℂ).toContinuousLinearMap
  have dt := tr.hasFDerivAt.comp_hasDerivAt 0
    ((softModeSection s).hasFDerivAt.comp_hasDerivAt 0
      (soft_nonlinear_hs_first hR M w e h probe q))
  have dg : HasDerivAt (fun x : ℂ => softTraceCorrection hR M w e h probe q s (x, 0)) 0 0 := by
    have df := (soft_restored_trace_first_zero R M w e (h probe) q hq).const_add
      (((-4 * w * (2 * Real.pi * R) ^ 4 / M) *
        ∑ axis : Fin 4, boxKernel R (h axis) : ℝ) : ℂ)
    simpa only [tr, LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply,
      utr, sub_self] using df.sub dt
  have out := dg.cexp.mul dd
  simp_rw [soft_cut_weight_actual_matrix]
  simpa only [softTraceCorrection, zero_mul, mul_zero, add_zero] using out

theorem soft_nonlinear_cut_second_zero {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (e : ℝ) (h : Fin 4 → ℝ) (hh : ∀ j, h j ∈ Icc (1 : ℝ) 2)
    (probe : Fin 4) (q : TorusMode) (hq : q ≠ 0) (ht : q probe = 0)
    (s : Finset TorusMode) :
    HasDerivAt (fun y : ℂ => softNonlinearCutWeight hR M w e h probe q (spinBox s) (0, y)) 0 0 := by
  apply (soft_nonlinear_cut_first_zero hR hw hM e h hh probe (-q) (neg_ne_zero.mpr hq)
    (by simpa using congrArg Neg.neg ht) s).congr_of_eventuallyEq
  exact Eventually.of_forall fun y => soft_cut_weight_swap hR M w e h probe q (spinBox s) y 0

theorem soft_weight_slice_holomorphic {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) :
    (∀ y : ℂ, Differentiable ℂ (fun x : ℂ => softNonlinearWeight hR M w e h probe q (x, y))) ∧
    (∀ x : ℂ, Differentiable ℂ (fun y : ℂ => softNonlinearWeight hR M w e h probe q (x, y))) := by
  have hu := soft_nonlinear_restored_sections hR M w e h probe q
  constructor
  · intro y
    apply differentiableOn_univ.mp
    apply (hu.comp (fun x : ℂ => (x, y)) (by simp) (by fun_prop)).differentiableOn
      (Eventually.of_forall fun s => ?_) isOpen_univ
    exact (((soft_nonlinear_cut_weight_contDiff hR M w e h probe q s).differentiable
      (by decide)).comp (by fun_prop : Differentiable ℂ (fun x : ℂ => (x, y)))).differentiableOn
  · intro x
    apply differentiableOn_univ.mp
    apply (hu.comp (fun y : ℂ => (x, y)) (by simp) (by fun_prop)).differentiableOn
      (Eventually.of_forall fun s => ?_) isOpen_univ
    exact (((soft_nonlinear_cut_weight_contDiff hR M w e h probe q s).differentiable
      (by decide)).comp (by fun_prop : Differentiable ℂ (fun y : ℂ => (x, y)))).differentiableOn

theorem soft_nonlinear_first_zero {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (e : ℝ) (h : Fin 4 → ℝ) (hh : ∀ j, h j ∈ Icc (1 : ℝ) 2)
    (probe : Fin 4) (q : TorusMode) (hq : q ≠ 0) (ht : q probe = 0) :
    HasDerivAt (fun x : ℂ => softNonlinearWeight hR M w e h probe q (x, 0)) 0 0 := by
  have hu := (soft_nonlinear_restored_sections hR M w e h probe q).comp
    (fun x : ℂ => (x, (0 : ℂ))) (mapsTo_univ _ (Set.univ : Set ℂ)) (by fun_prop)
  have hd := (hu.deriv (Eventually.of_forall fun s =>
    (((soft_nonlinear_cut_weight_contDiff hR M w e h probe q s).differentiable
      (by decide)).comp (by fun_prop : Differentiable ℂ (fun x : ℂ => (x, (0 : ℂ))))).differentiableOn)
      isOpen_univ).tendsto_at (mem_univ (0 : ℂ))
  have hc := hd.comp spin_exhaust
  have zero : deriv (fun x : ℂ => softNonlinearWeight hR M w e h probe q (x, 0)) 0 = 0 := by
    apply tendsto_nhds_unique hc
    change Tendsto (fun s : Finset TorusMode => deriv
      (fun x : ℂ => softNonlinearCutWeight hR M w e h probe q (spinBox s) (x, 0)) 0) atTop (𝓝 0)
    simp_rw [(soft_nonlinear_cut_first_zero hR hw hM e h hh probe q hq ht _).deriv]
    exact tendsto_const_nhds
  exact ((soft_weight_slice_holomorphic hR M w e h probe q).1 0 0).hasDerivAt.congr_deriv zero

theorem soft_nonlinear_second_zero {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (e : ℝ) (h : Fin 4 → ℝ) (hh : ∀ j, h j ∈ Icc (1 : ℝ) 2)
    (probe : Fin 4) (q : TorusMode) (hq : q ≠ 0) (ht : q probe = 0) :
    HasDerivAt (fun y : ℂ => softNonlinearWeight hR M w e h probe q (0, y)) 0 0 := by
  apply (soft_nonlinear_first_zero hR hw hM e h hh probe (-q) (neg_ne_zero.mpr hq)
    (by simpa using congrArg Neg.neg ht)).congr_of_eventuallyEq
  exact Eventually.of_forall fun y => soft_weight_swap hR M w e h probe q y 0

end UV.WilsonSoft

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Wilson vanishing source-jet audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WilsonSoft.soft_phase_swap,
    `UV.WilsonSoft.soft_restored_source_swap,
    `UV.WilsonSoft.soft_shifted_nonzero_trace,
    `UV.WilsonSoft.soft_nonlinear_cut_first_zero,
    `UV.WilsonSoft.soft_nonlinear_cut_second_zero,
    `UV.WilsonSoft.soft_weight_slice_holomorphic,
    `UV.WilsonSoft.soft_nonlinear_first_zero,
    `UV.WilsonSoft.soft_nonlinear_second_zero]
  for name in roots do
    unless env.contains name do throwError "Missing Wilson vanishing source-jet root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Wilson vanishing source-jet axiom {dependency}"
  Lean.logInfo m!"Wilson vanishing source-jet roots passed: {roots.size}"
  Lean.logInfo m!"Wilson vanishing source-jet namespace audit passed: {names.length}"
  Lean.logInfo m!"Wilson vanishing source-jet transitive axioms: {state.axioms.toList}"
