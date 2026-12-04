import UV.CompletionWeightedRadialMoments
import UV.CompletionWeightedRadialTrialBound
import UV.CompletionRadialMomentPolynomial
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Archimedean
import Lean.Util.CollectAxioms

/-! Profile-uniform bounds for the actual normalized ground-state moments.

Every sixth moment is first constructed as an integrable function by
the literal multiplier/Fatou recurrence. The independent coefficient
algebra then bounds its integral by C(k,c)(1+A)^(4k), with C(k,c)>0
independent of the profile. Monotonicity on 0<r<=1 covers all intervening
real nonnegative exponents.
-/

noncomputable section

open Set MeasureTheory Filter Real
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open scoped Topology

namespace UV.WeightedRadialSource

theorem inverseMomentDensity_mono {f g : ℝ → ℝ}
    (D : SourceFiniteCurvatureProfile f g) {c : ℝ} (S : RadialGroundState f c)
    {s t : ℝ} (hst : s ≤ t) :
    inverseMomentDensity f S.state s ≤ᵐ[radialMeasure]
      inverseMomentDensity f S.state t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (neg_le_neg hst))
    (mul_nonneg ((UV.WeightedRadialCurvatureSource.source_profile_positive D) hr).le (sq_nonneg (S.state r)))

theorem inverseMoment_integrable_of_le {f g : ℝ → ℝ}
    (D : SourceFiniteCurvatureProfile f g) {c : ℝ} (S : RadialGroundState f c)
    {s t : ℝ} (hst : s ≤ t)
    (hMt : Integrable (inverseMomentDensity f S.state t) radialMeasure) :
    Integrable (inverseMomentDensity f S.state s) radialMeasure ∧
      inverseMoment f S.state s ≤ inverseMoment f S.state t := by
  have hmono := inverseMomentDensity_mono D S hst
  have hMs : Integrable (inverseMomentDensity f S.state s) radialMeasure := by
    apply hMt.mono' (inverseMomentDensity_measurable D S s)
    filter_upwards [inverseMomentDensity_nonnegative D S s, hmono] with r hr hm
    rw [Real.norm_of_nonneg hr]
    exact hm
  exact ⟨hMs, integral_mono_ae hMs hMt hmono⟩

/-- Integrability is proved by induction before using the polynomial
upper bound on the ordinary integrals. -/
theorem source_inverse_six_moment_integrable {f g : ℝ → ℝ}
    (D : SourceFiniteCurvatureProfile f g) {c : ℝ} (hc : 0 < c)
    (S : RadialGroundState f c) (k : ℕ) :
    Integrable (inverseMomentDensity f S.state (6 * (k : ℝ))) radialMeasure := by
  induction k with
  | zero =>
    simpa only [Nat.cast_zero, mul_zero] using source_inverse_moment_zero_integrable D S
  | succ k ih =>
    have H := source_inverse_moment_boost D hc S (t := 6 * (k : ℝ)) (by positivity) ih
    simpa only [Nat.cast_add, Nat.cast_one, mul_add, mul_one] using H.1

/-- The exact sixth-moment polynomial has an explicit positive coefficient
depending only on k and the fixed positive charge. -/
theorem source_inverse_six_moment_polynomial {f g : ℝ → ℝ}
    (D : SourceFiniteCurvatureProfile f g) {c : ℝ} (hc : 0 < c)
    (S : RadialGroundState f c) (k : ℕ) :
    0 < UV.RadialMomentPolynomial.coefficient c k ∧
      Integrable (inverseMomentDensity f S.state (6 * (k : ℝ))) radialMeasure ∧
      inverseMoment f S.state (6 * (k : ℝ)) ≤
        UV.RadialMomentPolynomial.coefficient c k * (1 + action f g) ^ (4 * k) := by
  have hstep (n : ℕ) : inverseMoment f S.state (6 * ((n + 1 : ℕ) : ℝ)) ≤
      2 * (c / action f g)⁻¹ ^ 2 *
        (S.energy + (6 * (n : ℝ)) ^ 3 / (c / action f g)) *
          inverseMoment f S.state (6 * (n : ℝ)) := by
    have H := source_inverse_moment_boost D hc S (t := 6 * (n : ℝ))
      (by positivity) (source_inverse_six_moment_integrable D hc S n)
    simpa only [Nat.cast_add, Nat.cast_one, mul_add, mul_one] using H.2
  have hbound := UV.RadialMomentPolynomial.sixth_moment_induction
    (UV.WeightedRadialSource.action_positive D) hc ((UV.WeightedRadialSource.source_ground_energy_uniform D) c S)
    (fun n : ℕ => inverseMoment f S.state (6 * (n : ℝ)))
    (by simpa only [Nat.cast_zero, mul_zero] using inverseMoment_zero S)
    (fun n => inverseMoment_nonnegative D S (6 * (n : ℝ))) hstep k
  exact ⟨UV.RadialMomentPolynomial.coefficient_positive hc k,
    source_inverse_six_moment_integrable D hc S k, hbound⟩

theorem source_inverse_moment_below_six {f g : ℝ → ℝ}
    (D : SourceFiniteCurvatureProfile f g) {c : ℝ} (hc : 0 < c)
    (S : RadialGroundState f c) {s : ℝ} (_hs : 0 ≤ s) {k : ℕ}
    (hsk : s ≤ 6 * (k : ℝ)) :
    Integrable (inverseMomentDensity f S.state s) radialMeasure ∧
      0 ≤ inverseMoment f S.state s ∧
      inverseMoment f S.state s ≤
        UV.RadialMomentPolynomial.coefficient c k * (1 + action f g) ^ (4 * k) := by
  obtain ⟨_, hIk, hMk⟩ := source_inverse_six_moment_polynomial D hc S k
  obtain ⟨hIs, hMsk⟩ := inverseMoment_integrable_of_le D S hsk hIk
  exact ⟨hIs, inverseMoment_nonnegative D S s, hMsk.trans hMk⟩

/-- The order used by the bound depends on the requested exponent only. -/
def inverseMomentOrder (s : ℝ) : ℕ := Nat.ceil (s / 6)

theorem inverseMomentOrder_covers (s : ℝ) : s ≤ 6 * (inverseMomentOrder s : ℝ) := by
  have h := Nat.le_ceil (s / 6)
  dsimp only [inverseMomentOrder]
  linarith

/-- All real nonnegative inverse moments of the actual ground state are
integrable, with an explicit profile-independent coefficient. -/
theorem source_inverse_moment_polynomial {f g : ℝ → ℝ}
    (D : SourceFiniteCurvatureProfile f g) {c : ℝ} (hc : 0 < c)
    (S : RadialGroundState f c) (s : ℝ) (hs : 0 ≤ s) :
    0 < UV.RadialMomentPolynomial.coefficient c (inverseMomentOrder s) ∧
      Integrable (inverseMomentDensity f S.state s) radialMeasure ∧
      0 ≤ inverseMoment f S.state s ∧
      inverseMoment f S.state s ≤
        UV.RadialMomentPolynomial.coefficient c (inverseMomentOrder s) *
          (1 + action f g) ^ (4 * inverseMomentOrder s) := by
  exact ⟨UV.RadialMomentPolynomial.coefficient_positive hc _,
    source_inverse_moment_below_six D hc S hs (inverseMomentOrder_covers s)⟩

end UV.WeightedRadialSource

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted radial moment bounds audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadialSource.inverseMomentDensity_mono,
    `UV.WeightedRadialSource.inverseMoment_integrable_of_le,
    `UV.WeightedRadialSource.source_inverse_six_moment_integrable,
    `UV.WeightedRadialSource.source_inverse_six_moment_polynomial,
    `UV.WeightedRadialSource.source_inverse_moment_below_six,
    `UV.WeightedRadialSource.inverseMomentOrder_covers,
    `UV.WeightedRadialSource.source_inverse_moment_polynomial]
  for name in roots do
    unless env.contains name do throwError "Missing weighted radial moment bounds root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.WeightedRadialSource).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionWeightedRadialMomentBounds"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted radial moment bounds axiom {dependency}"
  Lean.logInfo m!"Weighted radial moment bounds roots passed: {roots.size}"
  Lean.logInfo m!"Weighted radial moment bounds namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted radial moment bounds transitive axioms: {state.axioms.toList}"
