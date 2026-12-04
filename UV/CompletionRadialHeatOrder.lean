import UV.ExpandedRadialOperatorHeatPreparation
import Lean.Util.CollectAxioms

/-! Order of actual radial heat operators from their actual resolvents.

The comparison is obtained by iterating positive resolvents and taking
the already proved strong Euler limit. It does not assume an order
property of the heat semigroups. The charged specialization is supplied
in the following module by a maximum principle for the Green response.
-/

noncomputable section

open Set Filter MeasureTheory
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology

namespace UV.RadialHeatOrder

theorem radial_nonnegative_zero : nonnegativeRadial (0 : RealRadialL2) := by
  filter_upwards [Lp.coeFn_zero ℝ 2 radialMeasure] with r hr
  simpa only [hr, Pi.zero_apply] using (le_refl (0 : ℝ))

theorem radial_nonnegative_add {f g : RealRadialL2}
    (hf : nonnegativeRadial f) (hg : nonnegativeRadial g) :
    nonnegativeRadial (f + g) := by
  filter_upwards [hf, hg, Lp.coeFn_add f g] with r hfr hgr hr
  simpa only [hr, Pi.add_apply] using add_nonneg hfr hgr

theorem positive_operator_iterate_nonnegative
    (T : RealRadialL2 →L[ℝ] RealRadialL2)
    (hT : ∀ f, nonnegativeRadial f → nonnegativeRadial (T f))
    (n : ℕ) (f : RealRadialL2) (hf : nonnegativeRadial f) :
    nonnegativeRadial (T^[n] f) := by
  induction n with
  | zero => simpa only [Function.iterate_zero_apply] using hf
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using hT _ ih

/-- Order is preserved under equal powers of two positive operators.
Commutation of the two operators is not required. -/
theorem positive_operator_iterate_order
    (T S : RealRadialL2 →L[ℝ] RealRadialL2)
    (hT : ∀ f, nonnegativeRadial f → nonnegativeRadial (T f))
    (hS : ∀ f, nonnegativeRadial f → nonnegativeRadial (S f))
    (hTS : ∀ f, nonnegativeRadial f → nonnegativeRadial (T f - S f))
    (n : ℕ) (f : RealRadialL2) (hf : nonnegativeRadial f) :
    nonnegativeRadial (T^[n] f - S^[n] f) := by
  induction n with
  | zero =>
    simpa only [Function.iterate_zero_apply, sub_self] using radial_nonnegative_zero
  | succ n ih =>
    have hSn := positive_operator_iterate_nonnegative S hS n f hf
    have hpos := radial_nonnegative_add (hT _ ih) (hTS _ hSn)
    have heq : T (T^[n] f - S^[n] f) + (T (S^[n] f) - S (S^[n] f)) =
        T (T^[n] f) - S (S^[n] f) := by
      rw [map_sub]
      abel
    rw [heq] at hpos
    simpa only [Function.iterate_succ_apply'] using hpos

/-- Resolvent comparison passes to the actual spectral heat operators
by strong convergence and the closed actual nonnegative L² cone. -/
theorem spectral_heat_order_of_resolvents {ι κ : Type*}
    (b₀ : HilbertBasis ι ℝ RealRadialL2) (r₀ : ι → ℝ) (hr₀ : ∀ i, 0 ≤ r₀ i)
    (b₁ : HilbertBasis κ ℝ RealRadialL2) (r₁ : κ → ℝ) (hr₁ : ∀ i, 0 ≤ r₁ i)
    (hR₀ : ∀ s, 0 < s → ∀ f, nonnegativeRadial f →
      nonnegativeRadial (spectralResolvent b₀ r₀ hr₀ s f))
    (hR₁ : ∀ s, 0 < s → ∀ f, nonnegativeRadial f →
      nonnegativeRadial (spectralResolvent b₁ r₁ hr₁ s f))
    (hR : ∀ s, 0 < s → ∀ f, nonnegativeRadial f →
      nonnegativeRadial
        (spectralResolvent b₀ r₀ hr₀ s f - spectralResolvent b₁ r₁ hr₁ s f))
    {t : ℝ} (ht : 0 < t) (f : RealRadialL2) (hf : nonnegativeRadial f) :
    nonnegativeRadial (spectralHeat b₀ r₀ hr₀ t f - spectralHeat b₁ r₁ hr₁ t f) := by
  apply nonnegativeRadial_isClosed.mem_of_tendsto
    ((spectralHeat_euler_limit b₀ r₀ hr₀ ht.le f).sub
      (spectralHeat_euler_limit b₁ r₁ hr₁ ht.le f))
  apply Eventually.of_forall
  intro n
  cases n with
  | zero =>
    simpa only [Function.iterate_zero_apply, sub_self] using radial_nonnegative_zero
  | succ n =>
    have hs : 0 < t / (n + 1 : ℕ) := div_pos ht (by positivity)
    exact positive_operator_iterate_order _ _ (hR₀ _ hs) (hR₁ _ hs) (hR _ hs)
      (n + 1) f hf

end UV.RadialHeatOrder

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Radial heat order audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RadialHeatOrder.radial_nonnegative_zero,
    `UV.RadialHeatOrder.radial_nonnegative_add,
    `UV.RadialHeatOrder.positive_operator_iterate_nonnegative,
    `UV.RadialHeatOrder.positive_operator_iterate_order,
    `UV.RadialHeatOrder.spectral_heat_order_of_resolvents]
  for name in roots do
    unless env.contains name do throwError "Missing radial heat order root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved radial heat order axiom {dependency}"
  Lean.logInfo m!"Radial heat order roots passed: {roots.size}"
  Lean.logInfo m!"Radial heat order namespace audit passed: {names.length}"
  Lean.logInfo m!"Radial heat order transitive axioms: {state.axioms.toList}"
