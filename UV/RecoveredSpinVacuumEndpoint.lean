import UV.CompletionNormalSpinPreparationHolonomy
import UV.RecoveredSpinWeightedVacuum
import Lean.Util.CollectAxioms

/-! The weighted norm is an increasing supremum of
continuous bounded-cutoff quadratic forms on the common radial L². -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.AdvanceCollarResonanceHeat (resonanceVacuum)
open UV.ExpandedTorusDeterminant (MomentumSpace torusVacuum)
open UV.NormalSpin
open UV.Continuation.SpinEndpoint (preparedVector_measurable)
namespace UV.Continuation.SpinVacuum

local instance : MeasurableSpace RealRadialL2 := borel _
local instance : BorelSpace RealRadialL2 := ⟨rfl⟩

/-- The actual torus weight has a measurable modification equal on the
whole supported positive radial interval. No restriction on Z at r=0. -/
theorem torus_vacuum_measurable (B : MomentumSpace ≃L[ℝ] MomentumSpace)
    {m κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) :
    Measurable (fun ν => preparedVacuum (torusVacuum B m κ) t ν) := by
  let Z := (Ioi (0 : ℝ)).piecewise (torusVacuum B m κ) (fun _ => 0)
  have hZ : Measurable Z :=
    (UV.ExpandedTorusDeterminant.torusVacuum_continuousOn (m := m) B hκ).measurable_piecewise continuousOn_const measurableSet_Ioi
  have hZeq {r : ℝ} (hr : 0 < r) : Z r = torusVacuum B m κ r :=
    Set.piecewise_eq_of_mem (Ioi (0 : ℝ)) _ _ hr
  have hp : ∀ᵐ r ∂radialMeasure, 0 ≤ Z r := by
    filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr
    rw [hZeq hr.1]
    exact (UV.ExpandedTorusDeterminant.torusVacuum_positive B hκ hr.1).le
  have he : ∀ ν, preparedVacuum (torusVacuum B m κ) t ν = preparedVacuum Z t ν := by
    intro ν
    unfold preparedVacuum resonanceVacuum
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr
    rw [hZeq hr.1]
  simp_rw [he]
  exact vacuum_measurable Z hZ hp ht

/-- The averaged normal-holonomy proposition for the same canonical vacuum
at fixed duration, under a lower-bounded density or normalized circle Haar law. -/
theorem prepared_normal_spin_average (B : MomentumSpace ≃L[ℝ] MomentumSpace)
    {m κ t : ℝ} (hm : 0 < m) (hκ : 0 < κ) (ht : 0 < t) :
    let V := preparedVacuum (torusVacuum B m κ) t
    Measurable V ∧
    (∀ ν : ℝ, 0 < ν → V ν < ⊤) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ ν in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (Real.exp (c * (ν ^ (-2 / 3 : ℝ) * (1 + |Real.log ν|) ^ 4))) ≤ V ν) ∧
    (∀ (ρ : ℝ → ℝ), Measurable ρ → ∀ {d ε : ℝ}, 0 < d → 0 < ε →
      ∀ a : ℝ, -1 < a → (∀ ν ∈ Ioc (0 : ℝ) ε, d * ν ^ a ≤ ρ ν) →
      (∫⁻ ν in Ioc (0 : ℝ) ε, V ν ∂volume.withDensity (fun ν => ENNReal.ofReal (ρ ν))) = ⊤) ∧
    (∀ q : ℤ, q ≠ 0 → ∀ shift : UnitAddCircle,
      (∫⁻ x : UnitAddCircle, V (UV.AdvanceCollarHolonomy.holonomyGap q shift x)) = ⊤) := by
  intro V
  obtain ⟨hfin, hbound⟩ := actual_spin_preparation_small_charge B hm hκ ht
  exact ⟨torus_vacuum_measurable B hκ ht, hfin, hbound,
    fun ρ hρm _ _ hd hε a _ hρ => actual_prepared_density_measure_vacuum_infinite
      B hm hκ ht hρm hd hε a hρ,
    fun _ hq shift => actual_prepared_haar_vacuum_infinite B hm hκ ht hq shift⟩

end UV.Continuation.SpinVacuum

run_cmd do
  if ← Lean.MonadLog.hasErrors then throwError "Weighted vacuum endpoint errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[`UV.Continuation.SpinVacuum.cutoff_norm_square,
    `UV.Continuation.SpinVacuum.vacuum_eq_iSup,
    `UV.Continuation.SpinVacuum.vacuum_measurable,
    `UV.Continuation.SpinVacuum.torus_vacuum_measurable,
    `UV.Continuation.SpinVacuum.prepared_normal_spin_average]
  for name in roots do
    unless env.contains name do throwError "Missing weighted-vacuum endpoint root {name}"
  let action : Lean.CollectAxioms.M Unit := do
    for name in roots do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for name in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains name do
      throwError "Unapproved weighted vacuum dependency {name}"
  Lean.logInfo m!"Weighted vacuum audited roots: {roots.size}"
