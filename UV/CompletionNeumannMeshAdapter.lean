import UV.CompletionNeumannMeshLimits
import UV.CompletionDiracArrowLocalCopies
import Lean.Util.CollectAxioms

/-! The literal local-copy matrix is the Fourier block diagonal of the
proved reflected normal mesh. Its inverse and sampled spin readout are
derived here, including the zero Fourier mode. -/

noncomputable section
open Matrix Set Filter Real
open scoped Topology BigOperators

namespace UV.ExpandedFredholm

def neumannComplexOperator (N : ℕ) (a q : ℝ) :
    Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ :=
  (NeumannMesh.operator N a q).map Complex.ofRealHom

theorem neumann_complex_isUnit (N : ℕ) {a : ℝ} (ha : 0 < a) (q : ℝ) :
    IsUnit (neumannComplexOperator N a q) :=
  (NeumannMesh.operator_isUnit N ha q).map Complex.ofRealHom.mapMatrix

theorem neumann_complex_solution (N : ℕ) {a : ℝ} (ha : 0 < a) (q : ℝ) :
    neumannComplexOperator N a q *ᵥ
        (fun i => (NeumannMesh.solution N a q (i.val + 1) : ℂ)) =
      fun i => (NeumannMesh.boundary N a i : ℂ) := by
  funext i
  have h := congrArg (fun t : ℝ => (t : ℂ))
    (congrFun (NeumannMesh.solution_solves N ha q) i)
  simpa only [neumannComplexOperator, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofRealHom_eq_coe] using h

theorem maxwell_mesh_operator_block (s : Finset MaxwellMomentum) (N : ℕ) (a : ℝ) :
    maxwellNormalMeshOperator s N a = Matrix.blockDiagonal
      (fun k : s => neumannComplexOperator N a ‖maxwellMomentum k.val‖) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst l
    simp only [maxwellNormalMeshOperator, Matrix.add_apply, maxwellNormalMeshOnsite,
      maxwellNormalMeshForward, maxwellNormalMeshBackward, Matrix.blockDiagonal_apply,
      neumannComplexOperator, Matrix.map_apply, NeumannMesh.operator_entry,
      Prod.mk.injEq, and_true, true_and, if_true, Complex.ofRealHom_eq_coe]
    split_ifs <;> push_cast <;> rfl
  · simp [maxwellNormalMeshOperator, maxwellNormalMeshOnsite,
      maxwellNormalMeshForward, maxwellNormalMeshBackward,
      Matrix.blockDiagonal_apply, h]

theorem maxwell_mesh_determinant_isUnit (s : Finset MaxwellMomentum) (N : ℕ)
    {a : ℝ} (ha : 0 < a) : IsUnit (maxwellNormalMeshOperator s N a).det := by
  rw [maxwell_mesh_operator_block]
  apply Matrix.isUnit_det_of_right_inverse (B := Matrix.blockDiagonal
    (fun k : s => (neumannComplexOperator N a ‖maxwellMomentum k.val‖)⁻¹))
  rw [← Matrix.blockDiagonal_mul]
  have h (k : s) : neumannComplexOperator N a ‖maxwellMomentum k.val‖ *
      (neumannComplexOperator N a ‖maxwellMomentum k.val‖)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (neumann_complex_isUnit N ha _))
  simp only [h]
  exact Matrix.blockDiagonal_one

def maxwellMeshSolution (s : Finset MaxwellMomentum) (N : ℕ) (a : ℝ) :
    Matrix (MaxwellNormalMeshIndex s N) s ℂ :=
  fun i k => if i.2 = k then
    (NeumannMesh.solution N a ‖maxwellMomentum k.val‖ (i.1.val + 1) : ℂ) else 0

theorem maxwell_mesh_solution (s : Finset MaxwellMomentum) (N : ℕ)
    {a : ℝ} (ha : 0 < a) :
    maxwellNormalMeshOperator s N a * maxwellMeshSolution s N a =
      maxwellNormalMeshBoundary s N a := by
  rw [maxwell_mesh_operator_block]
  ext ⟨i, k⟩ l
  by_cases h : k = l
  · subst l
    have hc := congrFun (neumann_complex_solution N ha ‖maxwellMomentum k.val‖) i
    by_cases hi : i = 0 <;> simpa [hi, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply,
      maxwellMeshSolution, maxwellNormalMeshBoundary, NeumannMesh.boundary,
      Matrix.mulVec, dotProduct, eq_comm] using hc
  · have hz (j : MaxwellNormalMeshIndex s N) :
        Matrix.blockDiagonal
            (fun p : s => neumannComplexOperator N a ‖maxwellMomentum p.val‖) (i, k) j *
          maxwellMeshSolution s N a j l = 0 := by
      rcases j with ⟨j, p⟩
      by_cases hp : k = p
      · subst p
        simp [Matrix.blockDiagonal_apply, maxwellMeshSolution, h]
      · simp [Matrix.blockDiagonal_apply, hp]
    simp only [Matrix.mul_apply, hz, Finset.sum_const_zero]
    simp [maxwellNormalMeshBoundary, h]

theorem maxwell_mesh_inverse_boundary (s : Finset MaxwellMomentum) (N : ℕ)
    {a : ℝ} (ha : 0 < a) :
    (maxwellNormalMeshOperator s N a)⁻¹ * maxwellNormalMeshBoundary s N a =
      maxwellMeshSolution s N a := by
  rw [← maxwell_mesh_solution s N ha, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (maxwell_mesh_determinant_isUnit s N ha), Matrix.one_mul]

theorem maxwell_mesh_readout (s : Finset MaxwellMomentum) (N : ℕ)
    {a : ℝ} (ha : 0 < a) (j : Fin (N + 2)) :
    maxwellNormalMeshReadout s N j * (maxwellNormalMeshOperator s N a)⁻¹ *
        maxwellNormalMeshBoundary s N a =
      Matrix.diagonal (fun k : s =>
        (NeumannMesh.solution N a ‖maxwellMomentum k.val‖ (j.val + 1) : ℂ)) := by
  rw [Matrix.mul_assoc, maxwell_mesh_inverse_boundary s N ha]
  ext k l
  rw [Matrix.mul_apply, Finset.sum_eq_single (j, k)]
  · by_cases h : k = l <;> simp [maxwellNormalMeshReadout, maxwellMeshSolution, h]
  · intro i _ hi
    simp [maxwellNormalMeshReadout, hi]
  · simp

section ScalarSpin

variable {b n p : Type*} [Fintype b] [Fintype n] [Fintype p]
  [DecidableEq b] [DecidableEq n] [DecidableEq p]

omit [Fintype b] [Fintype p] [DecidableEq b] [DecidableEq n] [DecidableEq p] in
theorem scalar_spin_matrix_mul (A : Matrix b n ℂ) (B : Matrix n p ℂ) :
    scalarSpinMatrix A * scalarSpinMatrix B = scalarSpinMatrix (A * B) := by
  ext ⟨a, i⟩ ⟨c, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, scalarSpinMatrix]
  rw [Finset.sum_eq_single a]
  · by_cases h : a = c <;> simp [h]
  · intro d _ hd
    simp [Ne.symm hd]
  · simp

omit [Fintype n] in
theorem scalar_spin_matrix_one : scalarSpinMatrix (1 : Matrix n n ℂ) = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b <;> simp [scalarSpinMatrix, Matrix.one_apply, hab]

theorem scalar_spin_matrix_inverse (A : Matrix n n ℂ) (hA : IsUnit A.det) :
    (scalarSpinMatrix A)⁻¹ = scalarSpinMatrix A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [scalar_spin_matrix_mul, Matrix.mul_nonsing_inv _ hA, scalar_spin_matrix_one]

theorem scalar_spin_matrix_determinant_isUnit (A : Matrix n n ℂ) (hA : IsUnit A.det) :
    IsUnit (scalarSpinMatrix A).det := by
  apply Matrix.isUnit_det_of_right_inverse (B := scalarSpinMatrix A⁻¹)
  rw [scalar_spin_matrix_mul, Matrix.mul_nonsing_inv _ hA, scalar_spin_matrix_one]

omit [Fintype n] in
theorem scalar_spin_matrix_diagonal (d : n → ℂ) :
    scalarSpinMatrix (Matrix.diagonal d) =
      Matrix.diagonal (fun i : Fin 4 × n => d i.2) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b <;> simp [scalarSpinMatrix, Matrix.diagonal_apply, hab]

end ScalarSpin

theorem maxwell_spin_mesh_determinant_isUnit (s : Finset MaxwellMomentum) (N : ℕ)
    {a : ℝ} (ha : 0 < a) :
    IsUnit (scalarSpinMatrix (maxwellNormalMeshOperator s N a)).det :=
  scalar_spin_matrix_determinant_isUnit _ (maxwell_mesh_determinant_isUnit s N ha)

theorem maxwell_spin_mesh_readout (s : Finset MaxwellMomentum) (N : ℕ)
    {a : ℝ} (ha : 0 < a) (j : Fin (N + 2)) :
    scalarSpinMatrix (maxwellNormalMeshReadout s N j) *
        (scalarSpinMatrix (maxwellNormalMeshOperator s N a))⁻¹ *
        scalarSpinMatrix (maxwellNormalMeshBoundary s N a) =
      Matrix.diagonal (fun i : MaxwellParentIndex s =>
        (NeumannMesh.solution N a ‖maxwellMomentum i.2.val‖ (j.val + 1) : ℂ)) := by
  rw [scalar_spin_matrix_inverse _ (maxwell_mesh_determinant_isUnit s N ha),
    scalar_spin_matrix_mul, scalar_spin_matrix_mul, maxwell_mesh_readout s N ha,
    scalar_spin_matrix_diagonal]

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Neumann mesh adapter audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.neumann_complex_isUnit,
    `UV.ExpandedFredholm.neumann_complex_solution,
    `UV.ExpandedFredholm.maxwell_mesh_operator_block,
    `UV.ExpandedFredholm.maxwell_mesh_determinant_isUnit,
    `UV.ExpandedFredholm.maxwell_mesh_solution,
    `UV.ExpandedFredholm.maxwell_mesh_inverse_boundary,
    `UV.ExpandedFredholm.maxwell_mesh_readout,
    `UV.ExpandedFredholm.scalar_spin_matrix_mul,
    `UV.ExpandedFredholm.scalar_spin_matrix_one,
    `UV.ExpandedFredholm.scalar_spin_matrix_inverse,
    `UV.ExpandedFredholm.scalar_spin_matrix_determinant_isUnit,
    `UV.ExpandedFredholm.scalar_spin_matrix_diagonal,
    `UV.ExpandedFredholm.maxwell_spin_mesh_determinant_isUnit,
    `UV.ExpandedFredholm.maxwell_spin_mesh_readout]
  for name in roots do
    unless env.contains name do throwError "Missing Neumann mesh adapter root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Neumann mesh adapter axiom {dependency}"
  Lean.logInfo m!"Neumann mesh adapter roots passed: {roots.size}"
  Lean.logInfo m!"Neumann mesh adapter namespace audit passed: {names.length}"
  Lean.logInfo m!"Neumann mesh adapter transitive axioms: {state.axioms.toList}"
