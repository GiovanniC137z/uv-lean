import UV.CompletionDiracArrowCurvature
import UV.ExpandedFredholmAnalyticDiracCompletion
import UV.CompletionDiracParentNormalization
import UV.GrassmannBerezinIntegral

/-! The fixed gamma5 row substitution, including its actual odd Jacobian
and its bordered charged source. The source transformation is polynomial
and is valid even when the interacting determinant vanishes.
-/

noncomputable section
open Matrix
open scoped BigOperators Matrix ComplexConjugate

namespace UV.DiracArrow

section DiagonalRows

variable {O : Type*} [DecidableEq O]

def diagonalRowLinear (s : O → ℂ) : OwnerVector O →ₗ[ℂ] OwnerVector O where
  toFun v := fun j => match j with
    | .inl i => s i * v (.inl i)
    | .inr i => v (.inr i)
  map_add' v w := by
    ext j
    cases j <;> simp [mul_add]
  map_smul' c v := by
    ext j
    cases j <;> simp [mul_left_comm]

def diagonalRowSubstitution (s : O → ℂ) : OwnerAlgebra O →ₐ[ℂ] OwnerAlgebra O :=
  ExteriorAlgebra.map (diagonalRowLinear s)

theorem diagonal_row_bar (s : O → ℂ) (i : O) :
    diagonalRowSubstitution s (barGenerator O i) = s i • barGenerator O i := by
  rw [diagonalRowSubstitution, barGenerator, ExteriorAlgebra.map_apply_ι]
  have h : diagonalRowLinear s (barVector O i) = s i • barVector O i := by
    ext j
    cases j with
    | inl j => by_cases h : j = i <;> simp [diagonalRowLinear, barVector, h]
    | inr j => simp [diagonalRowLinear, barVector]
  rw [h, map_smul]

theorem diagonal_row_column (s : O → ℂ) (i : O) :
    diagonalRowSubstitution s (columnGenerator O i) = columnGenerator O i := by
  rw [diagonalRowSubstitution, columnGenerator, ExteriorAlgebra.map_apply_ι]
  congr 1
  ext j
  cases j <;> simp [diagonalRowLinear, columnVector, Pi.single_apply]

variable [Fintype O]

theorem diagonal_row_quadratic_action (s : O → ℂ) (D : Matrix O O ℂ) :
    diagonalRowSubstitution s (quadraticAction O D) =
      quadraticAction O (Matrix.diagonal s * D) := by
  simp only [quadraticAction, map_sum, map_smul, map_mul,
    diagonal_row_bar, diagonal_row_column, smul_mul_assoc, smul_smul,
    Matrix.diagonal_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (D i j) (s i)]

end DiagonalRows

section Chirality

variable {K : Type*} [Fintype K] [DecidableEq K]

def chiralitySign (a : Fin 4) : ℂ := ExpandedFredholm.diracGamma5 a a

theorem chirality_sign_square (a : Fin 4) : chiralitySign a * chiralitySign a = 1 := by
  fin_cases a <;>
    norm_num [chiralitySign, ExpandedFredholm.dirac_gamma5_diagonal, Matrix.diagonal]

theorem chirality_sign_product : (∏ a : Fin 4, chiralitySign a) = 1 := by
  norm_num [chiralitySign, ExpandedFredholm.dirac_gamma5_diagonal,
    Fin.prod_univ_succ, Matrix.diagonal]

/-- Gamma5 acts on every spinor owner, including all hidden normal
coordinates. Its signs are the diagonal of the actual Dirac gamma5. -/
def ownerGamma5 (K : Type*) [Fintype K] [DecidableEq K] :
    Matrix (K × Fin 4) (K × Fin 4) ℂ :=
  Matrix.diagonal (fun i => chiralitySign i.2)

theorem owner_gamma5_entry (k l : K) (a b : Fin 4) :
    ownerGamma5 K (k, a) (l, b) =
      if k = l then ExpandedFredholm.diracGamma5 a b else 0 := by
  classical
  by_cases h : k = l
  · subst l
    simp [ownerGamma5, chiralitySign, ExpandedFredholm.dirac_gamma5_diagonal,
      Matrix.diagonal_apply]
  · simp [ownerGamma5, h]

theorem owner_gamma5_square : ownerGamma5 K * ownerGamma5 K = 1 := by
  rw [ownerGamma5, Matrix.diagonal_mul_diagonal]
  simp only [chirality_sign_square, Matrix.diagonal_one]

theorem owner_gamma5_det : (ownerGamma5 K).det = 1 := by
  rw [ownerGamma5, Matrix.det_diagonal, Fintype.prod_prod_type]
  simp only [chirality_sign_product, Finset.prod_const_one]

def gamma5RowSubstitution : OwnerAlgebra (K × Fin 4) →ₐ[ℂ] OwnerAlgebra (K × Fin 4) :=
  diagonalRowSubstitution (fun i : K × Fin 4 => chiralitySign i.2)

theorem gamma5_row_action (D : Matrix (K × Fin 4) (K × Fin 4) ℂ) :
    gamma5RowSubstitution (quadraticAction (K × Fin 4) (ownerGamma5 K * D)) =
      quadraticAction (K × Fin 4) D := by
  rw [gamma5RowSubstitution, diagonal_row_quadratic_action]
  change quadraticAction (K × Fin 4) (ownerGamma5 K * (ownerGamma5 K * D)) = _
  rw [← mul_assoc, owner_gamma5_square, Matrix.one_mul]

def gamma5RowMatrix :
    Matrix ((K × Fin 4) ⊕ (K × Fin 4)) ((K × Fin 4) ⊕ (K × Fin 4)) ℂ :=
  Matrix.fromBlocks (ownerGamma5 K) 0 0 1

theorem gamma5_row_linear_matrix :
    diagonalRowLinear (fun i : K × Fin 4 => chiralitySign i.2) =
      Matrix.toLin' (gamma5RowMatrix (K := K)).transpose := by
  ext v j
  cases j <;>
    simp [diagonalRowLinear, gamma5RowMatrix, ownerGamma5,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.diagonal_apply, Matrix.one_apply, ite_mul]

theorem gamma5_row_substitution_matrix :
    gamma5RowSubstitution (K := K) =
      ExteriorAlgebra.map (Matrix.toLin' (gamma5RowMatrix (K := K)).transpose) := by
  rw [gamma5RowSubstitution, diagonalRowSubstitution, gamma5_row_linear_matrix]

theorem gamma5_row_matrix_det : (gamma5RowMatrix (K := K)).det = 1 := by
  rw [gamma5RowMatrix, Matrix.det_fromBlocks_zero₂₁,
    owner_gamma5_det, Matrix.det_one, mul_one]

/-- The literal odd-coordinate substitution has unit Jacobian in
every ordering of the row/column generators, including the interleaved
orientation used by the finite parent Gaussian. -/
theorem gamma5_row_berezin_jacobian
    (e : Fin (Fintype.card ((K × Fin 4) ⊕ (K × Fin 4))) ≃
      ((K × Fin 4) ⊕ (K × Fin 4)))
    (P : ExteriorAlgebra ℂ
      (Fin (Fintype.card ((K × Fin 4) ⊕ (K × Fin 4))) → ℂ)) :
    berezinIntegral ℂ _
      (oddCoordinateSubstitution ℂ _
        ((gamma5RowMatrix (K := K)).submatrix e e) P) =
      berezinIntegral ℂ _ P := by
  rw [berezin_integral_coordinate_substitution,
    Matrix.det_submatrix_equiv_self, gamma5_row_matrix_det, one_mul]

variable {r : Type*} [Fintype r] [DecidableEq r]

/-- Both the charged matrix and the barred endpoint source undergo
the same fixed row change. The opposite source is unchanged. -/
theorem gamma5_bordered_row_change
    (D : Matrix (K × Fin 4) (K × Fin 4) ℂ)
    (R : Matrix r (K × Fin 4) ℂ) (Q : Matrix (K × Fin 4) r ℂ) :
    Matrix.fromBlocks (ownerGamma5 K) 0 0 (1 : Matrix r r ℂ) *
        Matrix.fromBlocks (ownerGamma5 K * D) (ownerGamma5 K * Q) (-R) 0 =
      Matrix.fromBlocks D Q (-R) 0 := by
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.one_mul, ← Matrix.mul_assoc, owner_gamma5_square]

/-- The integrated bordered Grassmann source is unchanged, including
at zeros of its interacting charged determinant. -/
theorem gamma5_bordered_berezin
    (D : Matrix (K × Fin 4) (K × Fin 4) ℂ)
    (R : Matrix r (K × Fin 4) ℂ) (Q : Matrix (K × Fin 4) r ℂ) :
    ChargedDirichlet.finiteBerezin
        (Matrix.fromBlocks (ownerGamma5 K * D) (ownerGamma5 K * Q) (-R) 0) =
      ChargedDirichlet.finiteBerezin (Matrix.fromBlocks D Q (-R) 0) := by
  rw [ChargedDirichlet.finite_berezin_eq_det, ChargedDirichlet.finite_berezin_eq_det]
  have h := congrArg Matrix.det (gamma5_bordered_row_change D R Q)
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, owner_gamma5_det,
    Matrix.det_one, mul_one, one_mul] at h
  exact h

end Chirality

end UV.DiracArrow

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Arrow-chirality audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.DiracArrow.owner_gamma5_entry,
    `UV.DiracArrow.owner_gamma5_det,
    `UV.DiracArrow.gamma5_row_action,
    `UV.DiracArrow.gamma5_row_substitution_matrix,
    `UV.DiracArrow.gamma5_row_berezin_jacobian,
    `UV.DiracArrow.gamma5_bordered_row_change,
    `UV.DiracArrow.gamma5_bordered_berezin]
  for name in roots do
    unless env.contains name do throwError "Missing arrow-chirality root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.DiracArrow).isPrefixOf name || (`UV.ChargedDirichlet).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionDiracArrow" then
      some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved arrow-chirality axiom {dependency}"
  Lean.logInfo m!"Arrow-chirality roots passed: {roots.size}"
  Lean.logInfo m!"Arrow-chirality namespace audit passed: {names.length}"
  Lean.logInfo m!"Arrow-chirality transitive axioms: {state.axioms.toList}"
