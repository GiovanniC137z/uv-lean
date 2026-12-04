import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Lean.Util.CollectAxioms

/-! A bounded-integral version of Fatou's lemma which establishes
integrability of the limiting function instead of presupposing it. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace UV.NonnegativeFatou

theorem integrable_limit_of_bounded_integrals {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : α → ℝ} {u : ℕ → α → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hu : ∀ n, Integrable (u n) μ)
    (hun : ∀ n, 0 ≤ᵐ[μ] u n) (hbound : ∀ n, (∫ x, u n x ∂μ) ≤ C)
    (hF : AEStronglyMeasurable F μ) (hFn : 0 ≤ᵐ[μ] F)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (F x))) :
    Integrable F μ ∧ (∫ x, F x ∂μ) ≤ C := by
  have hL : (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (u n x)) atTop ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hlim] with x hx
        exact ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (u n x) ∂μ) atTop :=
        lintegral_liminf_le' (fun n => (hu n).aemeasurable.ennreal_ofReal)
      _ ≤ ENNReal.ofReal C := by
        rw [liminf_eq_iSup_iInf_of_nat]
        refine iSup_le fun n => ?_
        refine iInf_le_of_le n (iInf_le_of_le le_rfl ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal (hu n) (hun n)]
        exact ENNReal.ofReal_le_ofReal (hbound n)
  have hFI : Integrable F μ :=
    ⟨hF, (hasFiniteIntegral_iff_ofReal hFn).mpr (hL.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hFI, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hFI hFn] at hL
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hL

end UV.NonnegativeFatou

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Nonnegative Fatou audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[`UV.NonnegativeFatou.integrable_limit_of_bounded_integrals]
  for name in roots do
    unless env.contains name do throwError "Missing nonnegative Fatou root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved nonnegative Fatou axiom {dependency}"
  Lean.logInfo m!"Nonnegative Fatou roots passed: {roots.size}"
  Lean.logInfo m!"Nonnegative Fatou namespace audit passed: {names.length}"
  Lean.logInfo m!"Nonnegative Fatou transitive axioms: {state.axioms.toList}"
