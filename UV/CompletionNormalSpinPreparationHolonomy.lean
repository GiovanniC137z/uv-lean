import UV.CompletionNormalSpinPreparationTorus
import UV.AdvanceCollarHolonomy
import Mathlib.MeasureTheory.Measure.WithDensity
import Lean.Util.CollectAxioms

/-! The actual prepared vacuum averaged over one shared flat holonomy.
The proof uses a measurable divergent lower function. Consequently it
does not assume measurable dependence of arbitrarily chosen spectral
coordinates on the charge. Density and Haar statements are about the
actual nonnegative extended vacuum integral, not a totalized real
integral or a separately normalized family of fibres.
-/

noncomputable section
open Set Filter MeasureTheory Real
open UV.AdvanceCollarResonanceScale (resonanceScale)
open UV.ResumeCollarSpectral (durationLog)
open UV.ExpandedTorusDeterminant (MomentumSpace torusVacuum)
open UV.AdvanceCollarHolonomy (holonomyGap charged_holonomy_gap_measure)
open scoped Topology ENNReal

namespace UV.NormalSpin

/-- Any nonnegative response with the derived resonance lower bound
has infinite integral against a density bounded below by a power near
zero. This holds for every real power, and hence for the source's
locally integrable density range a > -1. -/
theorem resonance_lower_density_lintegral_eq_top {V : ℝ → ℝ≥0∞} {ρ : ℝ → ℝ}
    {c m ε : ℝ} (hc : 0 < c) (hm : 0 < m) (hε : 0 < ε) (a : ℝ)
    (hρ : ∀ ν ∈ Ioc (0 : ℝ) ε, m * ν^a ≤ ρ ν)
    (hV : ∀ᶠ ν in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (Real.exp (c * resonanceScale ν)) ≤ V ν) :
    (∫⁻ ν in Ioc (0 : ℝ) ε, ENNReal.ofReal (ρ ν) * V ν) = ⊤ := by
  obtain ⟨T, hT, hbound⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hV
  let s := min T ε
  have hs : 0 < s := lt_min hT hε
  let G := fun ν : ℝ => Real.exp (c * resonanceScale ν)
  let F := fun ν : ℝ => (m * ν^a) * G ν
  have hbad : ¬ IntegrableOn F (Ioc (0 : ℝ) s) := by
    apply UV.FurtherBoundaryCollar.averaged_spin_vacuum_not_integrableOn
      (ρ := fun ν => m * ν^a) (V := G) hc hm hs a
      (fun _ _ => le_rfl)
    intro ν _
    simp only [G, resonanceScale, durationLog, mul_assoc, le_refl]
  have hFm : Measurable F := by
    unfold F G resonanceScale durationLog
    fun_prop
  have hFn : ∀ᵐ ν ∂volume.restrict (Ioc (0 : ℝ) s), 0 ≤ F ν := by
    filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) s) measurableSet_Ioc] with ν hν
    exact mul_nonneg (mul_nonneg hm.le (Real.rpow_nonneg hν.1.le a)) (Real.exp_nonneg _)
  have htop : (∫⁻ ν in Ioc (0 : ℝ) s, ENNReal.ofReal (F ν)) = ⊤ := by
    by_contra hfin
    exact hbad ((lintegral_ofReal_ne_top_iff_integrable hFm.aestronglyMeasurable hFn).mp hfin)
  have hge : (∫⁻ ν in Ioc (0 : ℝ) s, ENNReal.ofReal (F ν)) ≤
      ∫⁻ ν in Ioc (0 : ℝ) s, ENNReal.ofReal (ρ ν) * V ν := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) s) measurableSet_Ioc] with ν hν
    have hmν : 0 ≤ m * ν^a := mul_nonneg hm.le (Real.rpow_nonneg hν.1.le a)
    change ENNReal.ofReal ((m * ν ^ a) * G ν) ≤ _
    rw [ENNReal.ofReal_mul hmν]
    exact mul_le_mul'
      (ENNReal.ofReal_le_ofReal (hρ ν (Ioc_subset_Ioc_right (min_le_right _ _) hν)))
      (hbound (Ioc_subset_Ioc_right (min_le_left _ _) hν))
  exact top_unique (htop ▸ hge.trans
    (lintegral_mono_set (Ioc_subset_Ioc_right (min_le_right _ _))))

theorem actual_prepared_density_vacuum_infinite
    (B : MomentumSpace ≃L[ℝ] MomentumSpace) {m κ t : ℝ}
    (hm : 0 < m) (hκ : 0 < κ) (ht : 0 < t)
    {ρ : ℝ → ℝ} {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) (a : ℝ)
    (hρ : ∀ ν ∈ Ioc (0 : ℝ) ε, d * ν^a ≤ ρ ν) :
    (∫⁻ ν in Ioc (0 : ℝ) ε,
      ENNReal.ofReal (ρ ν) * preparedVacuum (torusVacuum B m κ) t ν) = ⊤ := by
  obtain ⟨c, hc, hbound⟩ := actual_prepared_torus_vacuum_lower B hm hκ ht
  exact resonance_lower_density_lintegral_eq_top hc hd hε a hρ hbound

/-- The same divergence under the actual measure with the specified
density, using one integration of the shared holonomy variable. -/
theorem actual_prepared_density_measure_vacuum_infinite
    (B : MomentumSpace ≃L[ℝ] MomentumSpace) {m κ t : ℝ}
    (hm : 0 < m) (hκ : 0 < κ) (ht : 0 < t)
    {ρ : ℝ → ℝ} (hρm : Measurable ρ) {d ε : ℝ}
    (hd : 0 < d) (hε : 0 < ε) (a : ℝ)
    (hρ : ∀ ν ∈ Ioc (0 : ℝ) ε, d * ν^a ≤ ρ ν) :
    (∫⁻ ν in Ioc (0 : ℝ) ε, preparedVacuum (torusVacuum B m κ) t ν
      ∂volume.withDensity (fun ν => ENNReal.ofReal (ρ ν))) = ⊤ := by
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume
    hρm.ennreal_ofReal (preparedVacuum (torusVacuum B m κ) t) measurableSet_Ioc
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact actual_prepared_density_vacuum_infinite B hm hκ ht hd hε a hρ

/-- A nonzero integer charge sends normalized circle Haar measure to
the uniform local angular representative. The lower-integral map
inequality transfers the proved infinite vacuum without imposing an
unproved measurability statement on a selected eigenbasis. -/
theorem actual_prepared_haar_vacuum_infinite
    (B : MomentumSpace ≃L[ℝ] MomentumSpace) {m κ t : ℝ}
    (hm : 0 < m) (hκ : 0 < κ) (ht : 0 < t)
    {q : ℤ} (hq : q ≠ 0) (shift : UnitAddCircle) :
    (∫⁻ x : UnitAddCircle,
      preparedVacuum (torusVacuum B m κ) t (holonomyGap q shift x)) = ⊤ := by
  have htop : (∫⁻ ν in Ioc (0 : ℝ) 1,
      preparedVacuum (torusVacuum B m κ) t ν) = ⊤ := by
    have h := actual_prepared_density_vacuum_infinite B hm hκ ht
      (ρ := fun _ => 1) (d := 1) zero_lt_one (ε := 1) zero_lt_one 0
      (fun _ _ => by simp)
    simpa only [ENNReal.ofReal_one, one_mul] using h
  have hmap := lintegral_map_le (preparedVacuum (torusVacuum B m κ) t)
    (holonomyGap q shift) (μ := (volume : Measure UnitAddCircle))
  rw [(charged_holonomy_gap_measure hq shift).map_eq, htop] at hmap
  exact top_unique hmap

/-- Complete analytic conclusions of the flat-holonomy example for
the constructed repulsive-spin realization and literal determinant. -/
theorem actual_spin_holonomy_preparation
    (B : MomentumSpace ≃L[ℝ] MomentumSpace) {m κ t : ℝ}
    (hm : 0 < m) (hκ : 0 < κ) (ht : 0 < t)
    {q : ℤ} (hq : q ≠ 0) (shift : UnitAddCircle) :
    (∀ ν : ℝ, 0 < ν → preparedVacuum (torusVacuum B m κ) t ν < ⊤) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ ν in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (Real.exp (c * resonanceScale ν)) ≤
        preparedVacuum (torusVacuum B m κ) t ν) ∧
    (∫⁻ x : UnitAddCircle,
      preparedVacuum (torusVacuum B m κ) t (holonomyGap q shift x)) = ⊤ :=
  ⟨(actual_spin_preparation_small_charge B hm hκ ht).1,
    (actual_spin_preparation_small_charge B hm hκ ht).2,
    actual_prepared_haar_vacuum_infinite B hm hκ ht hq shift⟩

end UV.NormalSpin

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Actual spin holonomy preparation audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.NormalSpin.resonance_lower_density_lintegral_eq_top,
    `UV.NormalSpin.actual_prepared_density_vacuum_infinite,
    `UV.NormalSpin.actual_prepared_density_measure_vacuum_infinite,
    `UV.NormalSpin.actual_prepared_haar_vacuum_infinite,
    `UV.NormalSpin.actual_spin_holonomy_preparation]
  for name in roots do
    unless env.contains name do throwError "Missing actual spin holonomy preparation root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved actual spin holonomy preparation axiom {dependency}"
  Lean.logInfo m!"Actual spin holonomy preparation roots passed: {roots.size}"
  Lean.logInfo m!"Actual spin holonomy preparation namespace audit passed: {names.length}"
  Lean.logInfo m!"Actual spin holonomy preparation transitive axioms: {state.axioms.toList}"
