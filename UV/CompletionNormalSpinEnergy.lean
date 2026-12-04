import UV.CompletionNormalSpinInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Lean.Util.CollectAxioms

/-! The original repulsive-spin Dirichlet energy on actual smooth tests.
The integration-by-parts argument is the same interval calculation as
ExpandedRadialOperatorEnergy, now with the literal spin potential.
No equality of closed forms is assumed here. -/

noncomputable section
open Set MeasureTheory
open UV.CollarEigenmode (RealRadialL2 regularRadial regularRadial_coe)
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped ContDiff InnerProductSpace
namespace UV.NormalSpin

def radialEnergy (ν : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ r, deriv u r ^ 2 + potential ν r * u r ^ 2 ∂radialMeasure

theorem potential_test_continuous (ν : ℝ) (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hsupp : tsupport u ⊆ Ioo 0 1) :
    Continuous (fun r => potential ν r * u r) := by
  have hu' := (contDiff_infty_iff_deriv.mp hu).2
  have h := (testExpression_continuous ν u hu hsupp).add
    (hu'.continuous_deriv (by simp))
  convert h using 1
  funext r
  simp [dirichletExpression]

theorem test_energy_integrable (ν : ℝ) (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hsupp : tsupport u ⊆ Ioo 0 1) :
    Integrable (fun r => deriv u r ^ 2 + potential ν r * u r ^ 2) radialMeasure := by
  have hV := (potential_test_continuous ν u hu hsupp).mul hu.continuous
  have hC := (hu.continuous_deriv (by simp)).pow 2 |>.add hV
  have h : Integrable (fun r => deriv u r ^ 2 + potential ν r * u r * u r)
      radialMeasure := hC.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  convert h using 1
  funext r
  ring

theorem test_integrationByParts (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (hsupp : tsupport u ⊆ Ioo 0 1) :
    (∫ r, u r * deriv (deriv u) r ∂radialMeasure) =
      -(∫ r, deriv u r ^ 2 ∂radialMeasure) := by
  have hu' := (contDiff_infty_iff_deriv.mp hu).2
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := 1) (u := u) (v := deriv u)
    (u' := deriv u) (v' := deriv (deriv u))
    (fun _ _ => (hu.differentiable (by simp)).differentiableAt.hasDerivAt)
    (fun _ _ => (hu'.differentiable (by simp)).differentiableAt.hasDerivAt)
    (hu'.continuous.intervalIntegrable 0 1)
    ((hu'.continuous_deriv (by simp)).intervalIntegrable 0 1)
  have h0 : u 0 = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => lt_irrefl 0 (hsupp h).1)
  have h1 : u 1 = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => lt_irrefl 1 (hsupp h).2)
  simpa [h0, h1, pow_two, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
    radialMeasure] using h

/-- The quadratic form of the actual operator agrees exactly with the
singular Dirichlet energy on every smooth supported test. -/
theorem radialOperator_test_energy {ν : ℝ} (hc : 0 < ν) (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hsupp : tsupport u ⊆ Ioo 0 1) :
    ⟪radialOperator hc ⟨regularRadial u hu.continuous,
      radialOperator_test_mem hc u hu hsupp⟩, regularRadial u hu.continuous⟫_ℝ =
      radialEnergy ν u := by
  have hu' := (contDiff_infty_iff_deriv.mp hu).2
  have hV : Integrable (fun r => potential ν r * u r ^ 2) radialMeasure := by
    have h : Integrable (fun r => potential ν r * u r * u r) radialMeasure :=
      ((potential_test_continuous ν u hu hsupp).mul hu.continuous).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    convert h using 1
    funext r
    ring
  have hD : Integrable (fun r => deriv u r ^ 2) radialMeasure :=
    (hu'.continuous.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hU : Integrable (fun r => u r * deriv (deriv u) r) radialMeasure :=
    (hu.continuous.mul (hu'.continuous_deriv (by simp))).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  rw [radialOperator_on_test hc u hu hsupp, L2.inner_def]
  calc
    _ = ∫ r, dirichletExpression ν u r * u r ∂radialMeasure := by
      apply integral_congr_ae
      filter_upwards [regularRadial_coe (dirichletExpression ν u)
        (testExpression_continuous ν u hu hsupp), regularRadial_coe u hu.continuous]
        with r hr hs
      simp [hr, hs, mul_comm]
    _ = (∫ r, potential ν r * u r ^ 2 ∂radialMeasure) -
        (∫ r, u r * deriv (deriv u) r ∂radialMeasure) := by
      rw [← integral_sub hV hU]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun r => by dsimp [dirichletExpression]; ring)
    _ = radialEnergy ν u := by
      rw [test_integrationByParts u hu hsupp, radialEnergy, integral_add hD hV]
      ring

end UV.NormalSpin

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Normal spin test energy audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.NormalSpin.potential_test_continuous,
    `UV.NormalSpin.test_energy_integrable,
    `UV.NormalSpin.test_integrationByParts,
    `UV.NormalSpin.radialOperator_test_energy]
  for name in roots do
    unless env.contains name do throwError "Missing Normal spin test energy root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Normal spin test energy axiom {dependency}"
  Lean.logInfo m!"Normal spin test energy roots passed: {roots.size}"
  Lean.logInfo m!"Normal spin test energy namespace audit passed: {names.length}"
  Lean.logInfo m!"Normal spin test energy transitive axioms: {state.axioms.toList}"
