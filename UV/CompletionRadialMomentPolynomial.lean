import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Explicit constants for the charged sixth-moment recurrence.
This module contains only the coefficient algebra and induction. Its
application to the actual integrable radial moments is separate.
-/

noncomputable section
open Real

namespace UV.RadialMomentPolynomial

def stepCoefficient (c : ℝ) (k : ℕ) : ℝ :=
  2 / c ^ 2 * (12 * π ^ 2 + 4 * c ^ 2 + (6 * (k : ℝ)) ^ 3 / c)

def coefficient (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => stepCoefficient c k * coefficient c k

theorem stepCoefficient_positive {c : ℝ} (hc : 0 < c) (k : ℕ) :
    0 < stepCoefficient c k := by
  unfold stepCoefficient
  have hbase : 0 < 12 * π ^ 2 + 4 * c ^ 2 := by positivity
  exact mul_pos (div_pos (by norm_num) (sq_pos_of_pos hc))
    (lt_of_lt_of_le hbase (le_add_of_nonneg_right (by positivity)))

theorem coefficient_positive {c : ℝ} (hc : 0 < c) (k : ℕ) :
    0 < coefficient c k := by
  induction k with
  | zero => simp only [coefficient, zero_lt_one]
  | succ k ih => exact mul_pos (stepCoefficient_positive hc k) ih

theorem recurrence_factor_bound {A c energy t : ℝ} (hA : 0 < A) (hc : 0 < c)
    (ht : 0 ≤ t) (henergy : energy ≤ 12 * π ^ 2 * (1 + A) ^ 2 + 4 * c ^ 2) :
    2 * (c / A)⁻¹ ^ 2 * (energy + t ^ 3 / (c / A)) ≤
      (2 / c ^ 2 * (12 * π ^ 2 + 4 * c ^ 2 + t ^ 3 / c)) * (1 + A) ^ 4 := by
  let q := 1 + A
  let L := 12 * π ^ 2 + 4 * c ^ 2 + t ^ 3 / c
  have hq : 1 ≤ q := by dsimp only [q]; linarith
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  have hAq : A ≤ q ^ 2 := by dsimp only [q]; nlinarith [sq_nonneg A]
  have hA2 : A ^ 2 ≤ q ^ 2 := by dsimp only [q]; nlinarith
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hcoef : 0 ≤ 2 / c ^ 2 := by positivity
  have henergy' : energy ≤ (12 * π ^ 2 + 4 * c ^ 2) * q ^ 2 := by
    have hlast := mul_le_mul_of_nonneg_left hq2 (show (0 : ℝ) ≤ 4 * c ^ 2 by positivity)
    dsimp only [q] at *
    nlinarith only [henergy, hlast]
  have ht' : t ^ 3 * (A / c) ≤ (t ^ 3 / c) * q ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hAq (show (0 : ℝ) ≤ t ^ 3 / c by positivity)
    convert h using 1; ring
  have hsum : energy + t ^ 3 * (A / c) ≤ L * q ^ 2 := by
    dsimp only [L]
    nlinarith only [henergy', ht']
  calc
    _ = (2 / c ^ 2) * A ^ 2 * (energy + t ^ 3 * (A / c)) := by
      field_simp [hA.ne', hc.ne']
    _ ≤ (2 / c ^ 2) * A ^ 2 * (L * q ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hcoef (sq_nonneg A))
    _ ≤ (2 / c ^ 2) * q ^ 2 * (L * q ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA2 hcoef)
        (mul_nonneg hL (sq_nonneg q))
    _ = _ := by dsimp only [L, q]; ring

/-- Polynomial growth follows from the actual recurrence once its moments
are supplied. This theorem does not assert their integrability. -/
theorem sixth_moment_induction {A c energy : ℝ} (hA : 0 < A) (hc : 0 < c)
    (henergy : energy ≤ 12 * π ^ 2 * (1 + A) ^ 2 + 4 * c ^ 2)
    (M : ℕ → ℝ) (hzero : M 0 = 1) (hnonneg : ∀ k, 0 ≤ M k)
    (hstep : ∀ k, M (k + 1) ≤
      2 * (c / A)⁻¹ ^ 2 * (energy + (6 * (k : ℝ)) ^ 3 / (c / A)) * M k) :
    ∀ k, M k ≤ coefficient c k * (1 + A) ^ (4 * k) := by
  intro k
  induction k with
  | zero => simp only [hzero, coefficient, mul_zero, pow_zero, mul_one, le_refl]
  | succ k ih =>
    have hF : 2 * (c / A)⁻¹ ^ 2 * (energy + (6 * (k : ℝ)) ^ 3 / (c / A)) ≤
        stepCoefficient c k * (1 + A) ^ 4 :=
      recurrence_factor_bound hA hc (by positivity) henergy
    have hC : 0 ≤ stepCoefficient c k * (1 + A) ^ 4 :=
      mul_nonneg (stepCoefficient_positive hc k).le (by positivity)
    calc
      M (k + 1) ≤
          (2 * (c / A)⁻¹ ^ 2 * (energy + (6 * (k : ℝ)) ^ 3 / (c / A))) * M k := hstep k
      _ ≤ (stepCoefficient c k * (1 + A) ^ 4) * M k :=
        mul_le_mul_of_nonneg_right hF (hnonneg k)
      _ ≤ (stepCoefficient c k * (1 + A) ^ 4) *
          (coefficient c k * (1 + A) ^ (4 * k)) :=
        mul_le_mul_of_nonneg_left ih hC
      _ = coefficient c (k + 1) * (1 + A) ^ (4 * (k + 1)) := by
        simp only [coefficient, Nat.mul_add, Nat.mul_one, pow_add]
        ring

end UV.RadialMomentPolynomial

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Radial moment polynomial audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RadialMomentPolynomial.stepCoefficient_positive,
    `UV.RadialMomentPolynomial.coefficient_positive,
    `UV.RadialMomentPolynomial.recurrence_factor_bound,
    `UV.RadialMomentPolynomial.sixth_moment_induction]
  for name in roots do
    unless env.contains name do throwError "Missing radial moment polynomial root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RadialMomentPolynomial).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRadialMomentPolynomial"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved radial moment polynomial axiom {dependency}"
  Lean.logInfo m!"Radial moment polynomial roots passed: {roots.size}"
  Lean.logInfo m!"Radial moment polynomial namespace audit passed: {names.length}"
  Lean.logInfo m!"Radial moment polynomial transitive axioms: {state.axioms.toList}"
