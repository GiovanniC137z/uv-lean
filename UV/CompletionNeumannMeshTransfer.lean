import UV.CompletionNeumannMeshMatrix
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.Deriv.Slope
import Lean.Util.CollectAxioms

/-! The literal cosh readout solves the centered reflected normal mesh.
Its inverse formula is derived using the proved mesh invertibility. -/

noncomputable section
open Matrix Set Filter Real
open scoped Topology BigOperators

namespace UV.NeumannMesh

def stepAngle (a q : ℝ) : ℝ := 2 * Real.arsinh (a * q / 2)

def rate (a q : ℝ) : ℝ := stepAngle a q / a

def solution (N : ℕ) (a q : ℝ) (n : ℕ) : ℝ :=
  Real.cosh (((N + 2 : ℕ) : ℝ) * stepAngle a q - (n : ℝ) * stepAngle a q) /
    Real.cosh (((N + 2 : ℕ) : ℝ) * stepAngle a q)

def boundary (N : ℕ) (a : ℝ) (i : Fin (N + 2)) : ℝ :=
  if i.val = 0 then (a ^ 2)⁻¹ else 0

theorem stepAngle_cosh (a q : ℝ) : Real.cosh (stepAngle a q) = 1 + a ^ 2 * q ^ 2 / 2 := by
  rw [stepAngle, Real.cosh_two_mul, Real.cosh_sq', Real.sinh_arsinh]
  ring

theorem stepAngle_zero (a : ℝ) : stepAngle a 0 = 0 := by simp [stepAngle]

theorem solution_boundary (N : ℕ) (a q : ℝ) : solution N a q 0 = 1 := by
  simp only [solution, Nat.cast_zero, zero_mul, sub_zero]
  exact div_self (Real.cosh_pos _).ne'

theorem solution_zero_frequency (N n : ℕ) (a : ℝ) : solution N a 0 n = 1 := by
  simp [solution, stepAngle_zero]

theorem solution_recurrence (N n : ℕ) (a q : ℝ) :
    solution N a q (n + 2) + solution N a q n =
      (2 + a ^ 2 * q ^ 2) * solution N a q (n + 1) := by
  let x := ((N + 2 : ℕ) : ℝ) * stepAngle a q - (n + 1 : ℕ) * stepAngle a q
  have hplus := Real.cosh_add x (stepAngle a q)
  have hminus := Real.cosh_sub x (stepAngle a q)
  have hcoef : 2 * Real.cosh (stepAngle a q) = 2 + a ^ 2 * q ^ 2 := by
    rw [stepAngle_cosh]
    ring
  have hleft : ((N + 2 : ℕ) : ℝ) * stepAngle a q - (n + 2 : ℕ) * stepAngle a q =
      x - stepAngle a q := by dsimp [x]; push_cast; ring
  have hright : ((N + 2 : ℕ) : ℝ) * stepAngle a q - (n : ℝ) * stepAngle a q =
      x + stepAngle a q := by dsimp [x]; push_cast; ring
  simp only [solution, hleft, hright]
  change Real.cosh (x - stepAngle a q) / _ + Real.cosh (x + stepAngle a q) / _ =
    (2 + a ^ 2 * q ^ 2) * (Real.cosh x / _)
  rw [← add_div, hplus, hminus, ← hcoef]
  ring

theorem solution_reflection (N : ℕ) (a q : ℝ) :
    solution N a q (N + 3) = solution N a q (N + 1) := by
  unfold solution
  have hleft : ((N + 2 : ℕ) : ℝ) * stepAngle a q - (N + 3 : ℕ) * stepAngle a q =
      -(stepAngle a q) := by push_cast; ring
  have hright : ((N + 2 : ℕ) : ℝ) * stepAngle a q - (N + 1 : ℕ) * stepAngle a q =
      stepAngle a q := by push_cast; ring
  rw [hleft, hright, Real.cosh_neg]

theorem operator_mul_sequence (N : ℕ) (a q : ℝ) (u : ℕ → ℝ) (i : Fin (N + 2)) :
    (operator N a q *ᵥ fun j => u (j.val + 1)) i =
      (2 / a ^ 2 + q ^ 2) * u (i.val + 1) +
      (if i.val + 1 < N + 2 then -(a ^ 2)⁻¹ * u (i.val + 2) else 0) +
      (if 0 < i.val then
        (if i.val = N + 1 then -2 * (a ^ 2)⁻¹ else -(a ^ 2)⁻¹) * u i.val else 0) := by
  have hf : (∑ j : Fin (N + 2),
      (if j.val = i.val + 1 then -(a ^ 2)⁻¹ else 0) * u (j.val + 1)) =
      if i.val + 1 < N + 2 then -(a ^ 2)⁻¹ * u (i.val + 2) else 0 := by
    by_cases hi : i.val + 1 < N + 2
    · let k : Fin (N + 2) := ⟨i.val + 1, hi⟩
      have he (j : Fin (N + 2)) : j.val = i.val + 1 ↔ j = k := (Fin.ext_iff (a := j) (b := k)).symm
      simp only [he, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, hi]
      rfl
    · have hz (j : Fin (N + 2)) : j.val ≠ i.val + 1 := by omega
      simp only [hz, if_false, zero_mul, Finset.sum_const_zero, hi]
  have hb : (∑ j : Fin (N + 2),
      (if i.val = j.val + 1 then
        (if i.val = N + 1 then -2 * (a ^ 2)⁻¹ else -(a ^ 2)⁻¹) else 0) * u (j.val + 1)) =
      if 0 < i.val then
        (if i.val = N + 1 then -2 * (a ^ 2)⁻¹ else -(a ^ 2)⁻¹) * u i.val else 0 := by
    by_cases hi : 0 < i.val
    · let k : Fin (N + 2) := ⟨i.val - 1, by omega⟩
      have he (j : Fin (N + 2)) : i.val = j.val + 1 ↔ j = k := by
        rw [Fin.ext_iff]
        dsimp [k]
        omega
      simp only [he, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, hi]
      rw [show k.val + 1 = i.val by dsimp [k]; omega]
    · have hz (j : Fin (N + 2)) : i.val ≠ j.val + 1 := by omega
      simp only [hz, if_false, zero_mul, Finset.sum_const_zero, hi]
  simp only [Matrix.mulVec, dotProduct, operator_entry, add_mul,
    Finset.sum_add_distrib]
  rw [hf, hb]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_mul]

theorem sequence_solves (N : ℕ) {a : ℝ} (ha : 0 < a) (q : ℝ) (u : ℕ → ℝ)
    (h0 : u 0 = 1)
    (hrec : ∀ n : ℕ, u (n + 2) + u n = (2 + a ^ 2 * q ^ 2) * u (n + 1))
    (href : u (N + 3) = u (N + 1)) :
    operator N a q *ᵥ (fun i => u (i.val + 1)) = boundary N a := by
  have hd : 2 / a ^ 2 + q ^ 2 = (a ^ 2)⁻¹ * (2 + a ^ 2 * q ^ 2) := by
    field_simp [ha.ne']
  funext i
  rw [operator_mul_sequence, hd]
  by_cases hi0 : i.val = 0
  · simp [boundary, hi0]
    have h := hrec 0
    simp only [Nat.zero_add, h0] at h
    linear_combination -(a ^ 2)⁻¹ * h
  · have hp : 0 < i.val := Nat.pos_of_ne_zero hi0
    by_cases hilast : i.val = N + 1
    · simp [boundary, hilast]
      have h := hrec (N + 1)
      rw [show N + 1 + 2 = N + 3 by omega, href] at h
      linear_combination -(a ^ 2)⁻¹ * h
    · have hn : i.val + 1 < N + 2 := by omega
      simp [hn, hp, hilast, boundary, hi0]
      linear_combination -(a ^ 2)⁻¹ * hrec i.val

theorem solution_solves (N : ℕ) {a : ℝ} (ha : 0 < a) (q : ℝ) :
    operator N a q *ᵥ (fun i => solution N a q (i.val + 1)) = boundary N a :=
  sequence_solves N ha q _ (solution_boundary N a q)
    (fun n => solution_recurrence N n a q) (solution_reflection N a q)

theorem inverse_boundary (N : ℕ) {a : ℝ} (ha : 0 < a) (q : ℝ) :
    (operator N a q)⁻¹ *ᵥ boundary N a = fun i => solution N a q (i.val + 1) := by
  rw [← solution_solves N ha q, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (operator_determinant_isUnit N ha q), Matrix.one_mulVec]

theorem rate_tendsto (q : ℝ) : Tendsto (fun a => rate a q) (𝓝[>] (0 : ℝ)) (𝓝 q) := by
  have hd : HasDerivAt (fun a : ℝ => 2 * Real.arsinh (a * q / 2)) q 0 := by
    convert ((((hasDerivAt_id (0 : ℝ)).mul_const q).div_const 2).arsinh).const_mul 2 using 1
    simp
    ring
  have h := hd.tendsto_slope_zero_right
  simpa only [rate, stepAngle, zero_add, zero_mul, zero_div, Real.arsinh_zero,
    mul_zero, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using h

end UV.NeumannMesh

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Neumann mesh transfer audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.NeumannMesh.stepAngle_cosh,
    `UV.NeumannMesh.stepAngle_zero,
    `UV.NeumannMesh.solution_boundary,
    `UV.NeumannMesh.solution_zero_frequency,
    `UV.NeumannMesh.solution_recurrence,
    `UV.NeumannMesh.solution_reflection,
    `UV.NeumannMesh.operator_mul_sequence,
    `UV.NeumannMesh.sequence_solves,
    `UV.NeumannMesh.solution_solves,
    `UV.NeumannMesh.inverse_boundary,
    `UV.NeumannMesh.rate_tendsto]
  for name in roots do
    unless env.contains name do throwError "Missing Neumann mesh transfer root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Neumann mesh transfer axiom {dependency}"
  Lean.logInfo m!"Neumann mesh transfer roots passed: {roots.size}"
  Lean.logInfo m!"Neumann mesh transfer namespace audit passed: {names.length}"
  Lean.logInfo m!"Neumann mesh transfer transitive axioms: {state.axioms.toList}"
