import UV.CompletionDiracArrowGaussian
import Lean.Util.CollectAxioms

/-! Literal endpoint generators in the same exterior algebra as the
curvature. The old owners are embedded without identification or new
copies. The two negative endpoint terms are then evaluated by the actual
ordered Berezin functional. -/

noncomputable section
open Matrix
open scoped BigOperators ComplexConjugate

namespace UV.DiracArrow

variable (O r : Type*)

def ownerSourceInclusion : OwnerVector O →ₗ[ℂ] OwnerVector (O ⊕ r) where
  toFun v q := match q with
    | Sum.inl (Sum.inl i) => v (Sum.inl i)
    | Sum.inr (Sum.inl i) => v (Sum.inr i)
    | Sum.inl (Sum.inr _) => 0
    | Sum.inr (Sum.inr _) => 0
  map_add' v w := by
    funext q
    rcases q with q | q <;> cases q <;> simp
  map_smul' c v := by
    funext q
    rcases q with q | q <;> cases q <;> simp

def ownerSourceEmbedding : OwnerAlgebra O →ₐ[ℂ] OwnerAlgebra (O ⊕ r) :=
  ExteriorAlgebra.map (ownerSourceInclusion O r)

variable [DecidableEq O] [DecidableEq r]

theorem owner_source_embedding_bar (i : O) :
    ownerSourceEmbedding O r (barGenerator O i) =
      barGenerator (O ⊕ r) (Sum.inl i) := by
  rw [ownerSourceEmbedding, barGenerator, ExteriorAlgebra.map_apply_ι, barGenerator]
  congr 1
  funext q
  rcases q with q | q <;> cases q <;>
    simp [ownerSourceInclusion, barVector, Pi.single_apply]

theorem owner_source_embedding_column (i : O) :
    ownerSourceEmbedding O r (columnGenerator O i) =
      columnGenerator (O ⊕ r) (Sum.inl i) := by
  rw [ownerSourceEmbedding, columnGenerator, ExteriorAlgebra.map_apply_ι, columnGenerator]
  congr 1
  funext q
  rcases q with q | q <;> cases q <;>
    simp [ownerSourceInclusion, columnVector, Pi.single_apply]

variable [Fintype O] [Fintype r]

omit [Fintype r] in
theorem owner_source_embedding_quadratic (D : Matrix O O ℂ) :
    ownerSourceEmbedding O r (quadraticAction O D) =
      ∑ i, ∑ j, D i j •
        (barGenerator (O ⊕ r) (Sum.inl i) * columnGenerator (O ⊕ r) (Sum.inl j)) := by
  simp only [quadraticAction, map_sum, map_smul, map_mul,
    owner_source_embedding_bar, owner_source_embedding_column]

/-- The endpoint columns and rows couple to new external owners in the
same exterior algebra. They are not added as independent copies of any
existing physical owner. -/
def euclideanSourceAction (A : OwnerAlgebra O)
    (S : Matrix O r ℂ) (T : Matrix r O ℂ) : OwnerAlgebra (O ⊕ r) :=
  ownerSourceEmbedding O r A -
    (∑ i, ∑ a, S i a •
      (barGenerator (O ⊕ r) (Sum.inl i) * columnGenerator (O ⊕ r) (Sum.inr a))) -
    (∑ a, ∑ j, T a j •
      (barGenerator (O ⊕ r) (Sum.inr a) * columnGenerator (O ⊕ r) (Sum.inl j)))

theorem euclidean_source_action_eq_quadratic (D : Matrix O O ℂ)
    (S : Matrix O r ℂ) (T : Matrix r O ℂ) :
    euclideanSourceAction O r (quadraticAction O D) S T =
      quadraticAction (O ⊕ r) (Matrix.fromBlocks D (-S) (-T) 0) := by
  rw [euclideanSourceAction, owner_source_embedding_quadratic]
  simp only [quadraticAction, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.neg_apply, Matrix.zero_apply, neg_smul, zero_smul,
    Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    sub_eq_add_neg, add_zero]
  abel

theorem euclidean_source_action_nilpotent (D : Matrix O O ℂ)
    (S : Matrix O r ℂ) (T : Matrix r O ℂ) :
    IsNilpotent (euclideanSourceAction O r (quadraticAction O D) S T) := by
  rw [euclidean_source_action_eq_quadratic]
  exact quadratic_action_nilpotent _

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- This equality starts with the literal old action and endpoint
generators. The established Euclidean orientation computes their joint
top coefficient, including its sign, without an interacting inverse. -/
theorem euclidean_source_bordered_gaussian
    (D : Matrix (K × Fin 4) (K × Fin 4) ℂ)
    (R : Matrix r (K × Fin 4) ℂ) (Q : Matrix (K × Fin 4) r ℂ) :
    SectorPlane.orderedBerezinIntegral (Fintype.card ((K × Fin 4) ⊕ r))
      (ownerReindex (Fintype.equivFin ((K × Fin 4) ⊕ r)).symm
        (IsNilpotent.exp (-euclideanSourceAction (K × Fin 4) r
          (quadraticAction (K × Fin 4) (ownerGamma5 K * D)) (ownerGamma5 K * Q) R))) =
      ChargedDirichlet.finiteBerezin (Matrix.fromBlocks D Q (-R) 0) := by
  rw [euclidean_source_action_eq_quadratic]
  exact euclidean_bordered_gaussian D R Q

end UV.DiracArrow

namespace UV.ChargedDirichlet

/-- Reorder only the exterior owners: boundary, hidden, source becomes
boundary, source, hidden. Row and column reorderings are identical. -/
def sourceHiddenSwap (b h r : Type*) : ((b ⊕ h) ⊕ r) ≃ ((b ⊕ r) ⊕ h) where
  toFun i := match i with
    | Sum.inl (Sum.inl j) => Sum.inl (Sum.inl j)
    | Sum.inl (Sum.inr j) => Sum.inr j
    | Sum.inr j => Sum.inl (Sum.inr j)
  invFun i := match i with
    | Sum.inl (Sum.inl j) => Sum.inl (Sum.inl j)
    | Sum.inl (Sum.inr j) => Sum.inr j
    | Sum.inr j => Sum.inl (Sum.inr j)
  left_inv i := by rcases i with (i | i) | i <;> rfl
  right_inv i := by rcases i with (i | i) | i <;> rfl

variable {n b l r : Type*}
variable [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b]
variable [Fintype l] [Fintype r] [DecidableEq r]

omit [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r] in
theorem normal_bordered_parent_source_reindex
    (H : Matrix n n ℂ) (J : Matrix n b ℂ) (C : Matrix l n ℂ)
    (V : Matrix l l ℂ) (D : Matrix b b ℂ)
    (R : Matrix r b ℂ) (Q : Matrix b r ℂ) :
    Matrix.fromBlocks (normalParentMatrix H J C V D)
        (Matrix.fromRows Q (0 : Matrix (n ⊕ n) r ℂ))
        (Matrix.fromCols (-R) (0 : Matrix r (n ⊕ n) ℂ)) (0 : Matrix r r ℂ) =
      (normalBorderedParent H J C V D R Q).submatrix
        (sourceHiddenSwap b (n ⊕ n) r) (sourceHiddenSwap b (n ⊕ n) r) := by
  ext i j
  rcases i with (i | i | i) | i <;> rcases j with (j | j | j) | j <;>
    simp [normalBorderedParent, normalParentMatrix, sourceHiddenSwap,
      Matrix.submatrix_apply, Matrix.conjTranspose_apply]

theorem normal_bordered_parent_source_berezin
    (H : Matrix n n ℂ) (J : Matrix n b ℂ) (C : Matrix l n ℂ)
    (V : Matrix l l ℂ) (D : Matrix b b ℂ)
    (R : Matrix r b ℂ) (Q : Matrix b r ℂ) :
    finiteBerezin (Matrix.fromBlocks (normalParentMatrix H J C V D)
        (Matrix.fromRows Q (0 : Matrix (n ⊕ n) r ℂ))
        (Matrix.fromCols (-R) (0 : Matrix r (n ⊕ n) ℂ)) (0 : Matrix r r ℂ)) =
      finiteBerezin (normalBorderedParent H J C V D R Q) := by
  rw [normal_bordered_parent_source_reindex]
  simp only [finite_berezin_eq_det, Matrix.det_submatrix_equiv_self]

end UV.ChargedDirichlet

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Exterior endpoint insertion audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.DiracArrow.owner_source_embedding_bar,
    `UV.DiracArrow.owner_source_embedding_column,
    `UV.DiracArrow.owner_source_embedding_quadratic,
    `UV.DiracArrow.euclidean_source_action_eq_quadratic,
    `UV.DiracArrow.euclidean_source_action_nilpotent,
    `UV.DiracArrow.euclidean_source_bordered_gaussian,
    `UV.ChargedDirichlet.normal_bordered_parent_source_reindex,
    `UV.ChargedDirichlet.normal_bordered_parent_source_berezin]
  for name in roots do
    unless env.contains name do throwError "Missing exterior endpoint insertion root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved exterior endpoint insertion axiom {dependency}"
  Lean.logInfo m!"Exterior endpoint insertion roots passed: {roots.size}"
  Lean.logInfo m!"Exterior endpoint insertion namespace audit passed: {names.length}"
  Lean.logInfo m!"Exterior endpoint insertion transitive axioms: {state.axioms.toList}"
