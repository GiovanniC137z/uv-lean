import UV.CompletionNormalSpinPreparationLower
import UV.CompletionNormalSpinWeighted
import Lean.Util.CollectAxioms

/-! The actual spin preparation with the literal heat-link determinant.
This combines the derived torus-product growth and the actual scalar
comparison with the same spin heat and incoming vector used in the
small-charge lower bound. In particular the weight is not an assumed
envelope, and the finite norm is represented by an actual L² vector.
-/

noncomputable section
open Set Filter MeasureTheory Real
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.AdvanceCollarResonanceBump
open UV.AdvanceCollarResonanceScale (resonanceScale)
open UV.AdvanceCollarResonanceHeat (resonanceVacuum)
open UV.ExpandedTorusDeterminant (MomentumSpace torusVacuum torusWeight)
open scoped Topology ENNReal InnerProductSpace

namespace UV.NormalSpin

theorem actual_prepared_torus_vacuum_lower (B : MomentumSpace ≃L[ℝ] MomentumSpace)
    {m κ t : ℝ} (hm : 0 < m) (hκ : 0 < κ) (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ ν in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (Real.exp (c * resonanceScale ν)) ≤
        preparedVacuum (torusVacuum B m κ) t ν := by
  obtain ⟨a, ha, hbound⟩ := UV.ExpandedTorusDeterminant.torusVacuum_exp_lower B hm hκ
  exact actual_prepared_vacuum_lower ha ht hbound

theorem actual_prepared_torus_vacuum_finite (B : MomentumSpace ≃L[ℝ] MomentumSpace)
    {ν m κ t : ℝ} (hν : 0 < ν) (hκ : 0 < κ) (ht : 0 < t) :
    preparedVacuum (torusVacuum B m κ) t ν < ⊤ := by
  rw [preparedVacuum_of_positive hν]
  change (∫⁻ r, ENNReal.ofReal
    (torusVacuum B m κ r * (preparationHeat hν t preparationIncoming r)^2)
      ∂radialMeasure) < ⊤
  simpa only [torusWeight, neg_zero, Real.rpow_zero, one_mul, preparationHeat] using
    actual_torus_spin_vacuum_finite B hν hκ ht (preparationSpectrum hν).basis
      (preparationSpectrum hν).eigenvalue (preparationSpectrum hν).eigenvector
      0 preparationIncoming preparationIncoming_nonnegative

theorem actual_prepared_torus_norm (B : MomentumSpace ≃L[ℝ] MomentumSpace)
    {ν m κ t : ℝ} (hν : 0 < ν) (hκ : 0 < κ) (ht : 0 < t) :
    ∃ w : RealRadialL2,
      (∀ᵐ r ∂radialMeasure,
        w r = sqrt (torusVacuum B m κ r) * preparationHeat hν t preparationIncoming r) ∧
      ENNReal.ofReal (‖w‖^2) = preparedVacuum (torusVacuum B m κ) t ν := by
  obtain ⟨w, hw⟩ := exists_torus_weighted_spin_state (m := m) B hν hκ ht
    (preparationSpectrum hν).basis (preparationSpectrum hν).eigenvalue
    (preparationSpectrum hν).eigenvector 0 preparationIncoming preparationIncoming_nonnegative
  have hn := torus_weighted_spin_state_norm_sq (m := m) B hν hκ
    (preparationSpectrum hν).basis (preparationSpectrum hν).eigenvalue
    (preparationSpectrum hν).eigenvector 0 preparationIncoming w hw
  have hi := actual_torus_spin_vacuum_integrable (m := m) B hν hκ ht
    (preparationSpectrum hν).basis (preparationSpectrum hν).eigenvalue
    (preparationSpectrum hν).eigenvector 0 preparationIncoming preparationIncoming_nonnegative
  simp only [torusWeight, neg_zero, Real.rpow_zero, one_mul] at hw hn hi
  refine ⟨w, hw, ?_⟩
  rw [hn, preparedVacuum_of_positive hν]
  apply ofReal_integral_eq_lintegral_ofReal hi
  filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr
  exact mul_nonneg (UV.ExpandedTorusDeterminant.torusVacuum_positive B hκ hr.1).le
    (sq_nonneg _)

/-- Both assertions concern the same fixed incoming state, exact
repulsive-spin operator and unrenormalized determinant weight. -/
theorem actual_spin_preparation_small_charge (B : MomentumSpace ≃L[ℝ] MomentumSpace)
    {m κ t : ℝ} (hm : 0 < m) (hκ : 0 < κ) (ht : 0 < t) :
    (∀ ν : ℝ, 0 < ν → preparedVacuum (torusVacuum B m κ) t ν < ⊤) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ ν in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal (Real.exp (c * resonanceScale ν)) ≤
          preparedVacuum (torusVacuum B m κ) t ν :=
  ⟨fun _ hν => actual_prepared_torus_vacuum_finite B hν hκ ht,
    actual_prepared_torus_vacuum_lower B hm hκ ht⟩

end UV.NormalSpin

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Actual spin torus preparation audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.NormalSpin.actual_prepared_torus_vacuum_lower,
    `UV.NormalSpin.actual_prepared_torus_vacuum_finite,
    `UV.NormalSpin.actual_prepared_torus_norm,
    `UV.NormalSpin.actual_spin_preparation_small_charge]
  for name in roots do
    unless env.contains name do throwError "Missing actual spin torus preparation root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved actual spin torus preparation axiom {dependency}"
  Lean.logInfo m!"Actual spin torus preparation roots passed: {roots.size}"
  Lean.logInfo m!"Actual spin torus preparation namespace audit passed: {names.length}"
  Lean.logInfo m!"Actual spin torus preparation transitive axioms: {state.axioms.toList}"
