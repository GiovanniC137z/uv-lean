import UV.CompletionDiracArrowSources
import UV.CompletionDiracArrowLocalCopies
import Lean.Util.CollectAxioms

/-! Boundary endpoint terms inserted into the literal local curvature.
They couple only to the retained ψ owner. The proof transports this
actual exterior-algebra integrand to the once-normalized bordered
parent, preserving all hidden owners and the Euclidean source signs. -/

noncomputable section
open Matrix Filter
open scoped Topology BigOperators Classical

namespace UV.ExpandedFredholm

variable {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

def maxwellArrowSourceQ (s : Finset MaxwellMomentum)
    (Q : Matrix (MaxwellParentIndex s) r ℂ) :
    Matrix (MaxwellArrowCarrier s n × Fin 4) r ℂ :=
  fun i a => match i.1 with
    | Sum.inl k => Q (i.2, k) a
    | Sum.inr _ => 0

def maxwellArrowSourceR (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ) :
    Matrix r (MaxwellArrowCarrier s n × Fin 4) ℂ :=
  fun a i => match i.1 with
    | Sum.inl k => R a (i.2, k)
    | Sum.inr _ => 0

omit [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] in
theorem maxwell_arrow_source_q_reindex (s : Finset MaxwellMomentum)
    (Q : Matrix (MaxwellParentIndex s) r ℂ) :
    maxwellArrowSourceQ (n := n) s Q =
      (Matrix.fromRows Q (0 : Matrix ((Fin 4 × n) ⊕ (Fin 4 × n)) r ℂ)).submatrix
        (maxwellArrowOwnerEquiv s n) id := by
  ext i a
  rcases i with ⟨i, j⟩
  rcases i with i | i | i <;> rfl

omit [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] in
theorem maxwell_arrow_source_r_neg_reindex (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ) :
    -maxwellArrowSourceR (n := n) s R =
      (Matrix.fromCols (-R) (0 : Matrix r ((Fin 4 × n) ⊕ (Fin 4 × n)) ℂ)).submatrix
        id (maxwellArrowOwnerEquiv s n) := by
  ext a i
  rcases i with ⟨i, j⟩
  rcases i with i | i | i <;>
    simp [maxwellArrowSourceR, maxwellArrowOwnerEquiv, Matrix.submatrix_apply]

/-- The source is a sum of actual generator bilinears added to the
embedded local curvature. γ₅ occurs only in the barred row convention,
and is removed by the already evaluated Euclidean Berezin orientation. -/
def maxwellLocalArrowSourceAction (m L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ) :
    DiracArrow.OwnerAlgebra ((MaxwellArrowCarrier s n × Fin 4) ⊕ r) :=
  DiracArrow.euclideanSourceAction (MaxwellArrowCarrier s n × Fin 4) r
    (maxwellLocalArrowCurvature m L x s e H J C)
    (DiracArrow.ownerGamma5 (MaxwellArrowCarrier s n) * maxwellArrowSourceQ (n := n) s Q)
    (maxwellArrowSourceR (n := n) s R)

theorem maxwell_local_arrow_source_action_eq_quadratic
    (m L : ℝ) (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ) :
    maxwellLocalArrowSourceAction m L x s e H J C R Q =
      DiracArrow.quadraticAction ((MaxwellArrowCarrier s n × Fin 4) ⊕ r)
        (Matrix.fromBlocks
          (DiracArrow.ownerGamma5 (MaxwellArrowCarrier s n) *
            maxwellArrowParentMatrix m L x s e H J C)
          (-(DiracArrow.ownerGamma5 (MaxwellArrowCarrier s n) * maxwellArrowSourceQ (n := n) s Q))
          (-maxwellArrowSourceR (n := n) s R) 0) := by
  rw [maxwellLocalArrowSourceAction, maxwell_local_arrow_curvature_eq_weighted_parent,
    DiracArrow.euclidean_source_action_eq_quadratic]
  congr! 1

theorem maxwell_local_arrow_source_nilpotent
    (m L : ℝ) (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ) :
    IsNilpotent (maxwellLocalArrowSourceAction m L x s e H J C R Q) := by
  rw [maxwell_local_arrow_source_action_eq_quadratic]
  exact DiracArrow.quadratic_action_nilpotent _

theorem maxwell_arrow_bordered_parent_berezin
    (m L : ℝ) (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ) :
    ChargedDirichlet.finiteBerezin
        (Matrix.fromBlocks (maxwellArrowParentMatrix m L x s e H J C)
          (maxwellArrowSourceQ (n := n) s Q) (-maxwellArrowSourceR (n := n) s R) (0 : Matrix r r ℂ)) =
      ChargedDirichlet.finiteBerezin
        (ChargedDirichlet.normalBorderedParent (scalarSpinMatrix H) (scalarSpinMatrix J)
          (scalarSpinMatrix C) ((Complex.I * (e : ℂ)) • maxwellParentPhoton L x s)
          (maxwellParentFree m s) R Q) := by
  let E := Equiv.sumCongr (maxwellArrowOwnerEquiv s n) (Equiv.refl r)
  let B := Matrix.fromBlocks (maxwellSpinScalarParent m L x s e H J C)
    (Matrix.fromRows Q (0 : Matrix ((Fin 4 × n) ⊕ (Fin 4 × n)) r ℂ))
    (Matrix.fromCols (-R) (0 : Matrix r ((Fin 4 × n) ⊕ (Fin 4 × n)) ℂ)) (0 : Matrix r r ℂ)
  have hB : Matrix.fromBlocks (maxwellArrowParentMatrix m L x s e H J C)
      (maxwellArrowSourceQ (n := n) s Q) (-maxwellArrowSourceR (n := n) s R) (0 : Matrix r r ℂ) =
      B.submatrix E E := by
    rw [maxwell_arrow_source_q_reindex, maxwell_arrow_source_r_neg_reindex]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> rfl
  rw [hB]
  have he : ChargedDirichlet.finiteBerezin (B.submatrix E E) =
      ChargedDirichlet.finiteBerezin B := by
    classical
    rw [ChargedDirichlet.finite_berezin_eq_det, ChargedDirichlet.finite_berezin_eq_det, Matrix.det_submatrix_equiv_self]
  rw [he]
  exact ChargedDirichlet.normal_bordered_parent_source_berezin
    (scalarSpinMatrix H) (scalarSpinMatrix J) (scalarSpinMatrix C)
    ((Complex.I * (e : ℂ)) • maxwellParentPhoton L x s) (maxwellParentFree m s) R Q

/-- The local curvature and both literal endpoint terms are integrated
together. This is an identity of their actual ordered exterior integral
with the physical bordered parent; no source-to-matrix identity is a premise. -/
theorem maxwell_local_arrow_source_gaussian
    (m L : ℝ) (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ) :
    SectorPlane.orderedBerezinIntegral (Fintype.card ((MaxwellArrowCarrier s n × Fin 4) ⊕ r))
      (DiracArrow.ownerReindex
        (Fintype.equivFin ((MaxwellArrowCarrier s n × Fin 4) ⊕ r)).symm
        (IsNilpotent.exp (-maxwellLocalArrowSourceAction m L x s e H J C R Q))) =
      ChargedDirichlet.finiteBerezin
        (ChargedDirichlet.normalBorderedParent (scalarSpinMatrix H) (scalarSpinMatrix J)
          (scalarSpinMatrix C) ((Complex.I * (e : ℂ)) • maxwellParentPhoton L x s)
          (maxwellParentFree m s) R Q) := by
  rw [maxwellLocalArrowSourceAction, maxwell_local_arrow_curvature_eq_weighted_parent,
    DiracArrow.euclidean_source_bordered_gaussian]
  exact maxwell_arrow_bordered_parent_berezin m L x s e H J C R Q

def maxwellLocalArrowSourceBerezin
    (m L : ℝ) (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ) : ℂ :=
  SectorPlane.orderedBerezinIntegral (Fintype.card ((MaxwellArrowCarrier s n × Fin 4) ⊕ r))
    (DiracArrow.ownerReindex (Fintype.equivFin ((MaxwellArrowCarrier s n × Fin 4) ⊕ r)).symm
      (IsNilpotent.exp (-maxwellLocalArrowSourceAction m L x s e H J C R Q)))

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Local curvature endpoint source audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_arrow_source_q_reindex,
    `UV.ExpandedFredholm.maxwell_arrow_source_r_neg_reindex,
    `UV.ExpandedFredholm.maxwell_local_arrow_source_action_eq_quadratic,
    `UV.ExpandedFredholm.maxwell_local_arrow_source_nilpotent,
    `UV.ExpandedFredholm.maxwell_arrow_bordered_parent_berezin,
    `UV.ExpandedFredholm.maxwell_local_arrow_source_gaussian]
  for name in roots do
    unless env.contains name do throwError "Missing local curvature endpoint source root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved local curvature endpoint source axiom {dependency}"
  Lean.logInfo m!"Local curvature endpoint source roots passed: {roots.size}"
  Lean.logInfo m!"Local curvature endpoint source namespace audit passed: {names.length}"
  Lean.logInfo m!"Local curvature endpoint source transitive axioms: {state.axioms.toList}"
