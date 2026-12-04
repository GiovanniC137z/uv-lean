import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-! Literal four-node curvature over one exterior algebra of charged owners.

This module constructs the selected arrow pairing. Every occurrence of a
charged row or column is a degree-one linear image in the same exterior
algebra. No new Grassmann owner is introduced by a repeated curvature copy.
The minus sign in the odd-block trace is evaluated using exterior algebra
anticommutation, before any integral or normal-ordering convention is used.

The product-reversing real-form adjoint below is constructed from coefficient
conjugation, exchange of owner rows and columns, and word reversal. It is not
the different Koszul-signed conjugation used in PhysicalGradedReality.
-/

noncomputable section
open Matrix
open scoped BigOperators ComplexConjugate

namespace UV.DiracArrow

section Arrows

variable {σ M : Type*} [Fintype σ] [AddCommGroup M] [Module ℂ M]

abbrev Nodes (σ : Type*) := Unit ⊕ (σ ⊕ (σ ⊕ σ))
abbrev Grassmann (M : Type*) [AddCommGroup M] [Module ℂ M] := ExteriorAlgebra ℂ M

def coefficient1 (U : Matrix σ σ ℂ) : Matrix (Nodes σ) (Nodes σ) (Grassmann M) :=
  fun x y => match x, y with
  | .inr (.inr (.inl i)), .inr (.inl j) => U i j • 1
  | _, _ => 0

def coefficient2 (ξ : σ → M) : Matrix (Nodes σ) (Nodes σ) (Grassmann M) :=
  fun x y => match x, y with
  | .inr (.inl i), .inl _ => ExteriorAlgebra.ι ℂ (ξ i)
  | _, _ => 0

def coefficient3 (V : Matrix σ σ ℂ) : Matrix (Nodes σ) (Nodes σ) (Grassmann M) :=
  fun x y => match x, y with
  | .inr (.inr (.inr i)), .inr (.inr (.inl j)) => V i j • 1
  | _, _ => 0

def coefficient4 (ζ : σ → M) : Matrix (Nodes σ) (Nodes σ) (Grassmann M) :=
  fun x y => match x, y with
  | .inl _, .inr (.inr (.inr j)) => ExteriorAlgebra.ι ℂ (ζ j)
  | _, _ => 0

def columnPath (ξ : σ → M) : Matrix (Nodes σ) (Nodes σ) (Grassmann M) :=
  fun x y => match x, y with
  | .inr (.inr (.inl i)), .inl _ => ExteriorAlgebra.ι ℂ (ξ i)
  | _, _ => 0

def rowPath (ζ : σ → M) : Matrix (Nodes σ) (Nodes σ) (Grassmann M) :=
  fun x y => match x, y with
  | .inl _, .inr (.inr (.inl j)) => ExteriorAlgebra.ι ℂ (ζ j)
  | _, _ => 0

/-- The neutral line is even; each of the three spin blocks is odd. -/
def supertrace (A : Matrix (Nodes σ) (Nodes σ) (Grassmann M)) : Grassmann M :=
  A (.inl ()) (.inl ()) - ∑ i,
    (A (.inr (.inl i)) (.inr (.inl i)) +
      A (.inr (.inr (.inl i))) (.inr (.inr (.inl i))) +
      A (.inr (.inr (.inr i))) (.inr (.inr (.inr i))))

theorem curvature12 (U : Matrix σ σ ℂ) (ξ : σ → M) :
    coefficient1 U * coefficient2 ξ - coefficient2 ξ * coefficient1 U =
      columnPath (fun i => ∑ j, U i j • ξ j) := by
  classical
  ext x y
  rcases x with ⟨⟩ | x | x | x <;> rcases y with ⟨⟩ | y | y | y <;>
    simp [coefficient1, coefficient2, columnPath, Matrix.mul_apply,
      Fintype.sum_sum_type, map_sum, map_smul]

theorem curvature43 (V : Matrix σ σ ℂ) (ζ : σ → M) :
    coefficient4 ζ * coefficient3 V - coefficient3 V * coefficient4 ζ =
      rowPath (fun j => ∑ i, V i j • ζ i) := by
  classical
  ext x y
  rcases x with ⟨⟩ | x | x | x <;> rcases y with ⟨⟩ | y | y | y <;>
    simp [coefficient3, coefficient4, rowPath, Matrix.mul_apply,
      Fintype.sum_sum_type, map_sum, map_smul]

theorem selected_path_supertrace (ζ ξ : σ → M) :
    supertrace (rowPath ζ * columnPath ξ + columnPath ξ * rowPath ζ) =
      (2 : ℂ) • (∑ i, ExteriorAlgebra.ι ℂ (ζ i) * ExteriorAlgebra.ι ℂ (ξ i)) := by
  classical
  have hswap (i : σ) :
      ExteriorAlgebra.ι ℂ (ξ i) * ExteriorAlgebra.ι ℂ (ζ i) =
        -(ExteriorAlgebra.ι ℂ (ζ i) * ExteriorAlgebra.ι ℂ (ξ i)) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (ξ i) (ζ i))
  simp only [supertrace, Matrix.add_apply, Matrix.mul_apply,
    Fintype.sum_sum_type, rowPath, columnPath, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add, Fintype.sum_unique]
  simp only [hswap, Finset.sum_neg_distrib, sub_neg_eq_add, two_smul]

def bilinear (U V : Matrix σ σ ℂ) (ζ ξ : σ → M) : Grassmann M :=
  ∑ i, ∑ j, (V * U) i j •
    (ExteriorAlgebra.ι ℂ (ζ i) * ExteriorAlgebra.ι ℂ (ξ j))

theorem composed_path_bilinear (U V : Matrix σ σ ℂ) (ζ ξ : σ → M) :
    (∑ k, ExteriorAlgebra.ι ℂ (∑ i, V i k • ζ i) *
      ExteriorAlgebra.ι ℂ (∑ j, U k j • ξ j)) = bilinear U V ζ ξ := by
  let T (k j i : σ) := (V i k * U k j) •
    (ExteriorAlgebra.ι ℂ (ζ i) * ExteriorAlgebra.ι ℂ (ξ j))
  calc
    _ = ∑ k, ∑ j, ∑ i, T k j i := by
      simp only [T, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum,
        smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul, mul_comm (U _ _)]
    _ = ∑ k, ∑ i, ∑ j, T k j i := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, T k j i := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, T k j i := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by simp only [T, bilinear, Matrix.mul_apply, Finset.sum_smul]

/-- The literal selected component pairing, with the source's factor
one half. No other curvature component has been suppressed as a matrix;
the pairing selects precisely the displayed two components. -/
def curvatureDensity (U V : Matrix σ σ ℂ) (ζ ξ : σ → M) : Grassmann M :=
  let F12 := coefficient1 U * coefficient2 ξ - coefficient2 ξ * coefficient1 U
  let F43 := coefficient4 ζ * coefficient3 V - coefficient3 V * coefficient4 ζ
  (1 / 2 : ℂ) • supertrace (F43 * F12 + F12 * F43)

theorem curvature_density_eq_bilinear (U V : Matrix σ σ ℂ) (ζ ξ : σ → M) :
    curvatureDensity U V ζ ξ = bilinear U V ζ ξ := by
  unfold curvatureDensity
  rw [curvature12, curvature43]
  dsimp only
  rw [selected_path_supertrace, smul_smul]
  norm_num only [one_div, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  exact composed_path_bilinear U V ζ ξ

end Arrows

section Owners

variable (O : Type*)

/-- There is one barred and one unbarred generator for each owner
coordinate. Curvature-copy labels do not occur in this index type. -/
abbrev OwnerVector := (O ⊕ O) → ℂ
abbrev OwnerAlgebra := ExteriorAlgebra ℂ (OwnerVector O)

private def liftOwnerMap {A : Type*} [Ring A] [Algebra ℂ A]
    (f : OwnerVector O →ₗ[ℂ] A) (hsq : ∀ v, f v * f v = 0) :
    OwnerAlgebra O →+* A := (ExteriorAlgebra.lift ℂ ⟨f, hsq⟩).toRingHom

private theorem liftOwnerMap_scalar {A : Type*} [Ring A] [Algebra ℂ A]
    (f : OwnerVector O →ₗ[ℂ] A) (hsq : ∀ v, f v * f v = 0) (c : ℂ) :
    liftOwnerMap O f hsq (algebraMap ℂ (OwnerAlgebra O) c) = algebraMap ℂ A c :=
  (ExteriorAlgebra.lift ℂ ⟨f, hsq⟩).commutes c

private def coefficientConjugation : OwnerAlgebra O →+* OwnerAlgebra O := by
  let g : OwnerVector O → OwnerAlgebra O := fun v =>
    ExteriorAlgebra.ι ℂ (fun i => star (v i))
  have hadd (v w : OwnerVector O) : g (v + w) = g v + g w := by
    simp only [g, Pi.add_apply, star_add, ← map_add]
    rfl
  have hsmul (c : ℂ) (v : OwnerVector O) : g (c • v) = star c • g v := by
    have h : (fun i => star ((c • v) i)) =
        star c • (fun i => star (v i)) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, StarMul.star_mul]
      exact mul_comm _ _
    change ExteriorAlgebra.ι ℂ _ = star c • ExteriorAlgebra.ι ℂ _
    rw [h, map_smul]
  have hsq (v : OwnerVector O) : g v * g v = 0 :=
    ExteriorAlgebra.ι_sq_zero _
  letI : Algebra ℂ (OwnerAlgebra O) := Algebra.compHom (OwnerAlgebra O) (starRingEnd ℂ)
  let f : OwnerVector O →ₗ[ℂ] OwnerAlgebra O :=
    { toFun := g
      map_add' := hadd
      map_smul' := hsmul }
  exact liftOwnerMap O f hsq

private theorem coefficient_conjugation_generator (v : OwnerVector O) :
    coefficientConjugation O (ExteriorAlgebra.ι ℂ v) =
      ExteriorAlgebra.ι ℂ (fun i => star (v i)) := by
  simp [coefficientConjugation, liftOwnerMap]

private theorem coefficient_conjugation_scalar (c : ℂ) :
    coefficientConjugation O (algebraMap ℂ (OwnerAlgebra O) c) =
      algebraMap ℂ (OwnerAlgebra O) (star c) := by
  unfold coefficientConjugation
  exact @liftOwnerMap_scalar O (OwnerAlgebra O) _
    (Algebra.compHom (OwnerAlgebra O) (starRingEnd ℂ)) _ _ c

private def swapOwners : OwnerVector O →ₗ[ℂ] OwnerVector O :=
  LinearMap.funLeft ℂ ℂ Sum.swap

/-- Product-reversing adjoint on the actual complex exterior algebra.
It exchanges independent row/column generators and conjugates scalars. -/
def ownerAdjoint (a : OwnerAlgebra O) : OwnerAlgebra O :=
  CliffordAlgebra.reverse (ExteriorAlgebra.map (swapOwners O) (coefficientConjugation O a))

theorem owner_adjoint_add (a b : OwnerAlgebra O) :
    ownerAdjoint O (a + b) = ownerAdjoint O a + ownerAdjoint O b := by
  simp only [ownerAdjoint, map_add]

theorem owner_adjoint_mul (a b : OwnerAlgebra O) :
    ownerAdjoint O (a * b) = ownerAdjoint O b * ownerAdjoint O a := by
  simp only [ownerAdjoint, map_mul, CliffordAlgebra.reverse.map_mul]

theorem owner_adjoint_scalar (c : ℂ) :
    ownerAdjoint O (algebraMap ℂ (OwnerAlgebra O) c) =
      algebraMap ℂ (OwnerAlgebra O) (star c) := by
  simp only [ownerAdjoint, coefficient_conjugation_scalar, AlgHom.commutes,
    CliffordAlgebra.reverse.commutes]

theorem owner_adjoint_generator (v : OwnerVector O) :
    ownerAdjoint O (ExteriorAlgebra.ι ℂ v) =
      ExteriorAlgebra.ι ℂ (fun i => star (v (Sum.swap i))) := by
  rw [ownerAdjoint, coefficient_conjugation_generator,
    ExteriorAlgebra.map_apply_ι, CliffordAlgebra.reverse_ι]
  rfl

theorem owner_adjoint_involutive : Function.Involutive (ownerAdjoint O) := by
  intro a
  induction a using ExteriorAlgebra.induction with
  | algebraMap c => rw [owner_adjoint_scalar, owner_adjoint_scalar, star_star]
  | ι v =>
    rw [owner_adjoint_generator, owner_adjoint_generator]
    congr 1
    funext i
    simp
  | mul a b ha hb => rw [owner_adjoint_mul, owner_adjoint_mul, ha, hb]
  | add a b ha hb => rw [owner_adjoint_add, owner_adjoint_add, ha, hb]

theorem owner_adjoint_zero : ownerAdjoint O 0 = 0 := by
  simpa only [map_zero, star_zero] using owner_adjoint_scalar O 0

def ownerAdjointAdd : OwnerAlgebra O →+ OwnerAlgebra O where
  toFun := ownerAdjoint O
  map_zero' := owner_adjoint_zero O
  map_add' := owner_adjoint_add O

theorem owner_adjoint_sum {T : Type*} (s : Finset T) (f : T → OwnerAlgebra O) :
    ownerAdjoint O (∑ i ∈ s, f i) = ∑ i ∈ s, ownerAdjoint O (f i) :=
  map_sum (ownerAdjointAdd O) f s

theorem owner_adjoint_smul (c : ℂ) (a : OwnerAlgebra O) :
    ownerAdjoint O (c • a) = star c • ownerAdjoint O a := by
  rw [Algebra.smul_def, owner_adjoint_mul, owner_adjoint_scalar, Algebra.smul_def]
  exact (Algebra.commutes (star c) (ownerAdjoint O a)).symm

theorem owner_adjoint_sub (a b : OwnerAlgebra O) :
    ownerAdjoint O (a - b) = ownerAdjoint O a - ownerAdjoint O b :=
  map_sub (ownerAdjointAdd O) a b

/-- The real-density operation of the specified product-reversing form. -/
def ownerRealPart (a : OwnerAlgebra O) : OwnerAlgebra O :=
  (1 / 2 : ℂ) • (a + ownerAdjoint O a)

theorem owner_real_part_sum {T : Type*} (s : Finset T) (f : T → OwnerAlgebra O) :
    ownerRealPart O (∑ i ∈ s, f i) = ∑ i ∈ s, ownerRealPart O (f i) := by
  simp only [ownerRealPart, owner_adjoint_sum, ← Finset.sum_add_distrib,
    Finset.smul_sum]

theorem owner_real_part_of_self_adjoint (a : OwnerAlgebra O)
    (ha : ownerAdjoint O a = a) : ownerRealPart O a = a := by
  rw [ownerRealPart, ha, ← two_smul ℂ, smul_smul]
  norm_num

variable [DecidableEq O]

def barVector (i : O) : OwnerVector O := Pi.single (.inl i) 1
def columnVector (i : O) : OwnerVector O := Pi.single (.inr i) 1
def barGenerator (i : O) : OwnerAlgebra O := ExteriorAlgebra.ι ℂ (barVector O i)
def columnGenerator (i : O) : OwnerAlgebra O := ExteriorAlgebra.ι ℂ (columnVector O i)

theorem owner_adjoint_bar (i : O) :
    ownerAdjoint O (barGenerator O i) = columnGenerator O i := by
  rw [barGenerator, owner_adjoint_generator, columnGenerator]
  congr 1
  funext j
  cases j <;> simp [barVector, columnVector, Pi.single_apply]

theorem owner_adjoint_column (i : O) :
    ownerAdjoint O (columnGenerator O i) = barGenerator O i := by
  rw [← owner_adjoint_bar O i, owner_adjoint_involutive]

/-- Two fixed real-form generators per complex row/column pair.
Their complex span recovers both independent Euclidean generators. -/
def realOwnerGenerator (i : O) : OwnerAlgebra O :=
  barGenerator O i + columnGenerator O i

def imaginaryOwnerGenerator (i : O) : OwnerAlgebra O :=
  Complex.I • (barGenerator O i - columnGenerator O i)

theorem real_owner_generator_fixed (i : O) :
    ownerAdjoint O (realOwnerGenerator O i) = realOwnerGenerator O i := by
  rw [realOwnerGenerator, owner_adjoint_add, owner_adjoint_bar, owner_adjoint_column]
  exact add_comm _ _

theorem imaginary_owner_generator_fixed (i : O) :
    ownerAdjoint O (imaginaryOwnerGenerator O i) = imaginaryOwnerGenerator O i := by
  rw [imaginaryOwnerGenerator, owner_adjoint_smul, owner_adjoint_sub,
    owner_adjoint_bar, owner_adjoint_column]
  simp only [Complex.star_def, Complex.conj_I, neg_smul, smul_sub]
  abel

theorem bar_generator_from_real_form (i : O) :
    (1 / 2 : ℂ) • realOwnerGenerator O i -
      (Complex.I / 2) • imaginaryOwnerGenerator O i = barGenerator O i := by
  rw [realOwnerGenerator, imaginaryOwnerGenerator, smul_smul]
  have h : Complex.I / 2 * Complex.I = (-1 / 2 : ℂ) := by
    rw [div_mul_eq_mul_div, ← pow_two, Complex.I_sq]
  rw [h]
  module

theorem column_generator_from_real_form (i : O) :
    (1 / 2 : ℂ) • realOwnerGenerator O i +
      (Complex.I / 2) • imaginaryOwnerGenerator O i = columnGenerator O i := by
  rw [realOwnerGenerator, imaginaryOwnerGenerator, smul_smul]
  have h : Complex.I / 2 * Complex.I = (-1 / 2 : ℂ) := by
    rw [div_mul_eq_mul_div, ← pow_two, Complex.I_sq]
  rw [h]
  module

variable [Fintype O]

def quadraticAction (D : Matrix O O ℂ) : OwnerAlgebra O :=
  ∑ i, ∑ j, D i j • (barGenerator O i * columnGenerator O j)

theorem owner_adjoint_quadratic_action (D : Matrix O O ℂ) :
    ownerAdjoint O (quadraticAction O D) = quadraticAction O Dᴴ := by
  simp only [quadraticAction, owner_adjoint_sum, owner_adjoint_smul,
    owner_adjoint_mul, owner_adjoint_bar, owner_adjoint_column,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

theorem quadratic_action_self_adjoint (D : Matrix O O ℂ) (hD : D.IsHermitian) :
    ownerAdjoint O (quadraticAction O D) = quadraticAction O D := by
  rw [owner_adjoint_quadratic_action, hD]

end Owners

section SpinCopies

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Each copy has four-dimensional spin nodes. Its rows and columns
are coordinate images in the one common owner algebra. -/
def spinCopyDensity (D : Matrix (K × Fin 4) (K × Fin 4) ℂ) (k l : K) :
    OwnerAlgebra (K × Fin 4) :=
  curvatureDensity (1 : Matrix (Fin 4) (Fin 4) ℂ)
    (D.submatrix (fun a => (k, a)) (fun b => (l, b)))
    (fun a => barVector (K × Fin 4) (k, a))
    (fun b => columnVector (K × Fin 4) (l, b))

theorem spin_copy_sum (D : Matrix (K × Fin 4) (K × Fin 4) ℂ) :
    (∑ k, ∑ l, spinCopyDensity D k l) = quadraticAction (K × Fin 4) D := by
  simp only [spinCopyDensity, curvature_density_eq_bilinear, bilinear,
    Matrix.mul_one, Matrix.submatrix_apply, quadraticAction,
    Fintype.sum_prod_type, barGenerator, columnGenerator]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]

/-- Summing the real selected curvature pairings realizes the actual
Hermitian quadratic form on the same independent owner generators. -/
theorem real_spin_copy_sum (D : Matrix (K × Fin 4) (K × Fin 4) ℂ)
    (hD : D.IsHermitian) :
    (∑ k, ∑ l, ownerRealPart (K × Fin 4) (spinCopyDensity D k l)) =
      quadraticAction (K × Fin 4) D := by
  simp_rw [← owner_real_part_sum (K × Fin 4) Finset.univ (fun l => spinCopyDensity D _ l)]
  rw [← owner_real_part_sum (K × Fin 4) Finset.univ, spin_copy_sum]
  exact owner_real_part_of_self_adjoint _ _ (quadratic_action_self_adjoint _ D hD)

end SpinCopies

end UV.DiracArrow

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Arrow-curvature audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.DiracArrow.curvature12,
    `UV.DiracArrow.curvature43,
    `UV.DiracArrow.curvature_density_eq_bilinear,
    `UV.DiracArrow.owner_adjoint_mul,
    `UV.DiracArrow.owner_adjoint_involutive,
    `UV.DiracArrow.owner_adjoint_quadratic_action,
    `UV.DiracArrow.spin_copy_sum,
    `UV.DiracArrow.real_spin_copy_sum]
  for name in roots do
    unless env.contains name do throwError "Missing arrow-curvature root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.DiracArrow).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionDiracArrowCurvature." then
      some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved arrow-curvature axiom {dependency}"
  Lean.logInfo m!"Arrow-curvature roots passed: {roots.size}"
  Lean.logInfo m!"Arrow-curvature namespace audit passed: {names.length}"
  Lean.logInfo m!"Arrow-curvature transitive axioms: {state.axioms.toList}"
