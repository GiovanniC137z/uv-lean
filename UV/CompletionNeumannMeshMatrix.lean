import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-! Invertibility of the actual centered Dirichlet/Neumann normal mesh.

The reflected endpoint has half weight. Multiplying its stiffness form
by the inverse endpoint weight gives the doubled last backward entry
of the manuscript's geometric matrix. This treats the zero Fourier
mode as well as every positive frequency, without a far-boundary mass.
-/

noncomputable section
open Matrix
open scoped BigOperators

namespace UV.NeumannMesh

def backwardShift (N : ℕ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
  fun i j => if i.val = j.val + 1 then 1 else 0

def difference (N : ℕ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
  1 - backwardShift N

def endpointWeight (N : ℕ) (i : Fin (N + 2)) : ℝ :=
  if i.val = N + 1 then 1 / 2 else 1

def rowScale (N : ℕ) (i : Fin (N + 2)) : ℝ :=
  if i.val = N + 1 then 2 else 1

def stiffness (N : ℕ) (a q : ℝ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
  (a ^ 2)⁻¹ • ((difference N)ᴴ * difference N) +
    Matrix.diagonal (fun i => q ^ 2 * endpointWeight N i)

def operator (N : ℕ) (a q : ℝ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
  Matrix.diagonal (rowScale N) * stiffness N a q

theorem difference_lower_triangular (N : ℕ) :
    (difference N).BlockTriangular OrderDual.toDual := by
  intro i j hij
  have hij' : i.val < j.val := hij
  have hne : i ≠ j := by intro h; subst j; omega
  have hshift : i.val ≠ j.val + 1 := by omega
  simp [difference, backwardShift, hne, hshift]

theorem difference_determinant (N : ℕ) : (difference N).det = 1 := by
  rw [Matrix.det_of_lowerTriangular _ (difference_lower_triangular N)]
  have hd (i : Fin (N + 2)) : difference N i i = 1 := by
    simp [difference, backwardShift]
  simp only [hd, Finset.prod_const_one]

theorem difference_isUnit (N : ℕ) : IsUnit (difference N) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [difference_determinant]
  exact isUnit_one

theorem shift_gram (N : ℕ) :
    (backwardShift N)ᴴ * backwardShift N =
      Matrix.diagonal (fun i : Fin (N + 2) => if i.val = N + 1 then 0 else 1) := by
  ext i j
  change (∑ k : Fin (N + 2), backwardShift N k i * backwardShift N k j) = _
  by_cases hi : i.val + 1 < N + 2
  · let k : Fin (N + 2) := ⟨i.val + 1, hi⟩
    have hsum : (∑ l : Fin (N + 2), backwardShift N l i * backwardShift N l j) =
        backwardShift N k i * backwardShift N k j := by
      apply Finset.sum_eq_single k
      · intro l _ hl
        have hli : l.val ≠ i.val + 1 := by
          intro he
          apply hl
          exact Fin.ext he
        simp only [backwardShift, if_neg hli, zero_mul]
      · simp
    have he : k.val = j.val + 1 ↔ i = j := by
      dsimp [k]
      simp only [Nat.add_right_cancel_iff, Fin.ext_iff]
    have hlast : i.val ≠ N + 1 := by omega
    rw [hsum]
    simp only [backwardShift, k, one_mul, he,
      Matrix.diagonal_apply, hlast, ↓reduceIte]
  · have hlast : i.val = N + 1 := by omega
    have hz (k : Fin (N + 2)) : backwardShift N k i = 0 := by
      have hk : k.val ≠ i.val + 1 := by omega
      simp only [backwardShift, if_neg hk]
    simp only [hz, zero_mul, Finset.sum_const_zero, Matrix.diagonal_apply, hlast,
      ↓reduceIte, ite_self]

theorem difference_gram (N : ℕ) :
    (difference N)ᴴ * difference N =
      1 - backwardShift N - (backwardShift N)ᴴ +
        Matrix.diagonal (fun i : Fin (N + 2) => if i.val = N + 1 then 0 else 1) := by
  rw [difference, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, shift_gram]
  abel

theorem stiffness_posDef (N : ℕ) {a : ℝ} (ha : 0 < a) (q : ℝ) :
    (stiffness N a q).PosDef := by
  have hd := Matrix.PosDef.conjTranspose_mul_self (difference N)
    (Matrix.mulVec_injective_of_isUnit (difference_isUnit N))
  have hpot : (Matrix.diagonal (fun i => q ^ 2 * endpointWeight N i)).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    dsimp [endpointWeight]
    split_ifs <;> positivity
  exact (hd.smul (by positivity : 0 < (a ^ 2)⁻¹)).add_posSemidef hpot

theorem operator_isUnit (N : ℕ) {a : ℝ} (ha : 0 < a) (q : ℝ) :
    IsUnit (operator N a q) := by
  have hscale : (Matrix.diagonal (rowScale N)).PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    dsimp [rowScale]
    split_ifs <;> norm_num
  exact hscale.isUnit.mul (stiffness_posDef N ha q).isUnit

theorem operator_determinant_isUnit (N : ℕ) {a : ℝ} (ha : 0 < a) (q : ℝ) :
    IsUnit (operator N a q).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (operator_isUnit N ha q)

theorem operator_entry (N : ℕ) (a q : ℝ) (i j : Fin (N + 2)) :
    operator N a q i j =
      (if i = j then 2 / a ^ 2 + q ^ 2 else 0) +
      (if j.val = i.val + 1 then -(a ^ 2)⁻¹ else 0) +
      (if i.val = j.val + 1 then
        (if i.val = N + 1 then -2 * (a ^ 2)⁻¹ else -(a ^ 2)⁻¹) else 0) := by
  rw [operator, Matrix.diagonal_mul, stiffness, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, difference_gram]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, star_trivial, Matrix.diagonal_apply,
    backwardShift, rowScale, endpointWeight]
  by_cases hij : i = j
  · subst j
    have hs : i.val ≠ i.val + 1 := by omega
    simp only [if_neg hs]
    split_ifs <;> ring
  · by_cases hilast : i.val = N + 1
    · have hforward : j.val ≠ i.val + 1 := by omega
      simp only [if_neg hij, if_pos hilast, if_neg hforward]
      split_ifs <;> ring
    · simp only [if_neg hij, if_neg hilast]
      split_ifs <;> ring

end UV.NeumannMesh

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Neumann mesh matrix audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.NeumannMesh.difference_lower_triangular,
    `UV.NeumannMesh.difference_determinant,
    `UV.NeumannMesh.difference_isUnit,
    `UV.NeumannMesh.shift_gram,
    `UV.NeumannMesh.difference_gram,
    `UV.NeumannMesh.stiffness_posDef,
    `UV.NeumannMesh.operator_isUnit,
    `UV.NeumannMesh.operator_determinant_isUnit,
    `UV.NeumannMesh.operator_entry]
  for name in roots do
    unless env.contains name do throwError "Missing Neumann mesh matrix root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Neumann mesh matrix axiom {dependency}"
  Lean.logInfo m!"Neumann mesh matrix roots passed: {roots.size}"
  Lean.logInfo m!"Neumann mesh matrix namespace audit passed: {names.length}"
  Lean.logInfo m!"Neumann mesh matrix transitive axioms: {state.axioms.toList}"
