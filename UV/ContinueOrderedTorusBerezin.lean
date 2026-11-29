import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Finite exterior-algebra Gaussian and endpoint minors. -/
noncomputable section
open Matrix

namespace UV.SectorPlane

private def interleave {V : Type*} : (n : ℕ) → (Fin n → V × V) → Fin (2*n) → V
  | 0, _ => Fin.elim0
  | n+1, A => Fin.cons (A 0).1 (Fin.cons (A 0).2 (interleave n (fun j => A j.succ)))

private def kineticRows {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) :
    ((Fin N ⊕ Fin N) → ℂ) × ((Fin N ⊕ Fin N) → ℂ) :=
  ((Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℂ) 0 0 M) (.inl i),
   (Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℂ) 0 0 M) (.inr i))

/-- Product of the finite fermionic Gaussian factors. Each bilinear is made
from one barred generator and one kinetic row of unbarred generators. -/
def orderedBerezinGaussian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :=
  (List.ofFn (fun i => 1+ExteriorAlgebra.ι ℂ (kineticRows M i).1 *
      ExteriorAlgebra.ι ℂ (kineticRows M i).2)).prod

private def pairedBasis : (n : ℕ) → Fin (2*n) ≃ (Fin n ⊕ Fin n)
  | 0 => (Equiv.equivOfIsEmpty (Fin 0) (Fin 0 ⊕ Fin 0))
  | n+1 =>
    { toFun := Fin.cases (.inl 0) (Fin.cases (.inr 0) (fun j => Sum.map Fin.succ Fin.succ (pairedBasis n j)))
      invFun := Sum.elim (Fin.cases 0 (fun i => ((pairedBasis n).symm (.inl i)).succ.succ))
        (Fin.cases 1 (fun i => ((pairedBasis n).symm (.inr i)).succ.succ))
      left_inv := by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        refine Fin.cases ?_ (fun k => ?_) j
        · rfl
        change Sum.elim _ _ (Sum.map Fin.succ Fin.succ (pairedBasis n k)) = _
        cases h : pairedBasis n k with
        | inl v => change ((pairedBasis n).symm (.inl v)).succ.succ = _; rw [←h,Equiv.symm_apply_apply]
        | inr v => change ((pairedBasis n).symm (.inr v)).succ.succ = _; rw [←h,Equiv.symm_apply_apply]
      right_inv := by
        intro p
        cases p with
        | inl j =>
          refine Fin.cases ?_ (fun i => ?_) j
          · rfl
          change Sum.map Fin.succ Fin.succ (pairedBasis n ((pairedBasis n).symm (.inl i))) = _
          rw [Equiv.apply_symm_apply]; rfl
        | inr j =>
          refine Fin.cases ?_ (fun i => ?_) j
          · rfl
          change Sum.map Fin.succ Fin.succ (pairedBasis n ((pairedBasis n).symm (.inr i))) = _
          rw [Equiv.apply_symm_apply]; rfl }

private theorem interleave_basis {V : Type*} (n : ℕ) (F : (Fin n ⊕ Fin n) → V) :
    interleave n (fun i => (F (.inl i),F (.inr i))) = fun i => F (pairedBasis n i) := by
  induction n with
  | zero => ext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun k => ?_) j
    exact congrFun (ih (fun x => F (Sum.map Fin.succ Fin.succ x))) k

private theorem berezin_product {V : Type*} [AddCommGroup V] [Module ℂ V] :
    ∀ (n : ℕ) (A : Fin n → V × V) (f : ∀ i, V [⋀^Fin i]→ₗ[ℂ] ℂ),
      (∀ i, i < 2*n → f i = 0) →
      ExteriorAlgebra.liftAlternating f
        ((List.ofFn fun j => 1+ExteriorAlgebra.ι ℂ (A j).1*ExteriorAlgebra.ι ℂ (A j).2).prod) =
        f (2*n) (interleave n A) := by
  intro n
  induction n with
  | zero => intro A f _; simp [interleave,Subsingleton.elim (Fin.elim0 : Fin 0 → V) 0]
  | succ n ih =>
    intro A f hz
    let v := (A 0).1
    let w := (A 0).2
    let d (i : ℕ) := ((f (i+1+1)).curryLeft v).curryLeft w
    let As (j : Fin n) := A j.succ
    have h0 : ∀ i, i<2*n → f i=0 := fun i h => hz i (by omega)
    have h1 : ∀ i, i<2*n → d i=0 := by
      intro i hi; simp [d,hz (i+1+1) (by omega)]
    rw [List.ofFn_succ,List.prod_cons,add_mul,one_mul,map_add,mul_assoc,
      ExteriorAlgebra.liftAlternating_ι_mul,ExteriorAlgebra.liftAlternating_ι_mul]
    change ExteriorAlgebra.liftAlternating f _+ExteriorAlgebra.liftAlternating d _ = _
    rw [ih As f h0,ih As d h1,hz (2*n) (by omega)]
    simp [d,v,w,As,interleave,AlternatingMap.curryLeft_apply_apply]
    rfl

/-- Top exterior coefficient in the interleaved orientation
`bar₁,psi₁,bar₂,psi₂,…`. Reindexing the columns and rows together fixes
the Gaussian normalization independently of the matrix size. -/
def orderedBerezinIntegral (n : ℕ) : ExteriorAlgebra ℂ ((Fin n ⊕ Fin n) → ℂ) →ₗ[ℂ] ℂ :=
  let E : ((Fin n ⊕ Fin n) → ℂ) →ₗ[ℂ] (Fin (2*n) → ℂ) :=
    LinearMap.funLeft ℂ ℂ (pairedBasis n)
  ExteriorAlgebra.liftAlternating (fun i => if h : i=2*n then h.symm ▸
    ((Matrix.detRowAlternating : (Fin (2*n) → ℂ) [⋀^Fin (2*n)]→ₗ[ℂ] ℂ).compLinearMap E) else 0)

/-- Berezin evaluation of the unsourced finite Gaussian as an actual
top-degree coefficient of its Grassmann exponential (each square-zero
even bilinear contributes a factor `1 + barᵢ (M psi)ᵢ`). -/
theorem ordered_torus_berezin_gaussian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    orderedBerezinIntegral n (orderedBerezinGaussian M) = M.det := by
  unfold orderedBerezinIntegral orderedBerezinGaussian
  rw [berezin_product n (kineticRows M) _ (by intro i hi; simp [ne_of_lt hi]),dif_pos rfl]
  let B := Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 M
  change Matrix.det ((fun i j => interleave n (fun k => (B (.inl k), B (.inr k))) i (pairedBasis n j)) :
    Matrix (Fin (2*n)) (Fin (2*n)) ℂ) = _
  rw [interleave_basis n B]
  change (B.submatrix (pairedBasis n) (pairedBasis n)).det = _
  rw [Matrix.det_submatrix_equiv_self,show B.det = _ from Matrix.det_fromBlocks_zero₂₁ _ _ _,Matrix.det_one,one_mul]

/-- The alternating finite-source endpoint coefficient, evaluated by a
bordered determinant in a finite cutoff. Schur complementation leaves the
closed-sector determinant times the determinant of the exact open
contractions. The empty endpoint set supplies the closed determinant. -/
theorem ordered_torus_cutoff_endpoint_minor {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (S V : Matrix I I ℂ) (R : Matrix J I ℂ) (Q : Matrix I J ℂ)
    (hu : IsUnit (1+S*V)) :
    (Matrix.fromBlocks (1+S*V) (S*Q) (-R) (0 : Matrix J J ℂ)).det =
      (1+S*V).det * (R*((1+S*V)⁻¹*S)*Q).det := by
  letI := hu.invertible
  rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv]
  simp [Matrix.mul_assoc]

/-- Integrating the full bordered Gaussian in the exterior algebra leaves
the exact Schur endpoint determinant times the vacuum normalization;
no Gaussian integral evaluation is assumed. -/
theorem ordered_torus_berezin_endpoints {n r : ℕ} (S V : Matrix (Fin n) (Fin n) ℂ)
    (R : Matrix (Fin r) (Fin n) ℂ) (Q : Matrix (Fin n) (Fin r) ℂ) (hu : IsUnit (1+S*V)) :
    let e := (finSumFinEquiv : (Fin n ⊕ Fin r) ≃ Fin (n+r)).symm
    let B := (Matrix.fromBlocks (1+S*V) (S*Q) (-R) 0).submatrix e e
    orderedBerezinIntegral _ (orderedBerezinGaussian B) =
      orderedBerezinIntegral _ (orderedBerezinGaussian (1+S*V)) * (R*((1+S*V)⁻¹*S)*Q).det := by
  intro e B
  rw [ordered_torus_berezin_gaussian,ordered_torus_berezin_gaussian,show B.det = _ from Matrix.det_submatrix_equiv_self e _]
  exact ordered_torus_cutoff_endpoint_minor S V R Q hu

end UV.SectorPlane
