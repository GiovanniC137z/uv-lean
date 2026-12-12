import UV.ContinueTwoBandRelativeSourceSeries
import UV.ContinueTwoBandGaussianMarks
import Mathlib.Data.Matrix.Composition

/-! Translation-invariant Fourier coefficients of the two-band relative
determinant. A finite set S cuts the orbit of one continuous momentum.
An edge is an actual Fourier shift, with no wrap at the boundary. -/
noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator
namespace UV.SectorPlane.RelativeOrbit
abbrev P := ℝ × Spatial
abbrev B := TwoBandMatrix
abbrev Mat (S : Finset P) := Matrix S S B
abbrev flatten (S : Finset P) := compRingEquiv S (Fin 2) ℂ

variable {ι : Type} (q : ι → P) (F : ι → P → B) (S : Finset P)

def edge (x : P) (i : ι) : Mat S :=
  Matrix.of fun a b => if (a:P)+q i = b then F i (x+a) else 0

def shift (l : List ι) := (l.map q).sum
def walk : List ι → P → B
  | [],_ => 1
  | i::l,x => F i x * walk l (x+q i)
def stays : List ι → P → Prop
  | [],_ => True
  | i::l,a => a+q i ∈ S ∧ stays l (a+q i)
def path (x : P) (l : List ι) := (l.map (edge q F S x)).prod
open scoped Classical in
theorem path_entry (l : List ι) (x : P) (a b : S) :
    path q F S x l a b =
    if stays q S l a ∧ (a:P) + shift q l = b then walk q F l (x+a) else 0 := by
  classical
  induction l generalizing a with
  | nil => simp [path,stays,shift,walk,Matrix.one_apply,Subtype.ext_iff]
  | cons i l ih =>
    change (edge q F S x i * path q F S x l) a b = _
    rw [Matrix.mul_apply]
    by_cases h : (a:P)+q i ∈ S
    · let c : S := ⟨a+q i,h⟩
      rw [sum_eq_single c]
      · rw [ih]
        simp [edge,stays,h,shift,c,walk,add_assoc,mul_ite]
      · intro y _ hy
        have hn : (a:P)+q i ≠ y := fun he => hy (Subtype.ext he.symm)
        simp [edge,hn]
      · simp
    · rw [sum_eq_zero]
      · simp [stays,h]
      · intro y _
        have hn : (a:P)+q i ≠ y := fun he => h (he.symm ▸ y.property)
        simp [edge,hn]

theorem flat_trace (M : Mat S) :
    (flatten S M).trace = ∑ a : S, (M a a).trace := by
  simp only [Matrix.trace,Fintype.sum_prod_type]
  rfl

open scoped Classical in
theorem path_trace (l : List ι) (x : P) :
    (flatten S (path q F S x l)).trace =
      ∑ a : S, if stays q S l a ∧ shift q l = 0 then (walk q F l (x+a)).trace else 0 := by
  classical
  rw [flat_trace]
  apply sum_congr rfl
  intro a _
  rw [path_entry]
  simp [apply_ite Matrix.trace]

def symbol (m g σ : ℝ) (x : P) :=
  twoBandSymbol m (twoBandSpatialHop g σ x.2) x.1
def R (m g σ : ℝ) (x : P) :=
  twoBandResolvent m (twoBandSpatialHop g σ x.2) x.1
def diagOp (D : P → B) (x : P) : Mat S :=
  Matrix.diagonal fun a => D (x+a)

theorem left (D : P → B) (x : P) (i : ι) :
    diagOp S D x * edge q F S x i = edge q (fun j y => D y * F j y) S x i := by
  ext a b : 1
  simp [diagOp,Matrix.diagonal_mul,edge,mul_ite]

theorem inverse {m : ℝ} (hm : 0<m) (g σ : ℝ) (x : P) :
    IsUnit (flatten S (diagOp S (symbol m g σ) x)) ∧
    Ring.inverse (flatten S (diagOp S (symbol m g σ) x)) = flatten S (diagOp S (R m g σ) x) := by
  let A := diagOp S (symbol m g σ) x
  let C := diagOp S (R m g σ) x
  have ha : A * C = 1 := by
    ext i j : 1
    by_cases h : i=j
    · subst j
      simp [A,C,diagOp,symbol,R,(twoBand_resolvent_inverse hm _ _).1]
    · simp [A,C,diagOp,h]
  have hb : C * A = 1 := by
    ext i j : 1
    by_cases h : i=j
    · subst j
      simp [A,C,diagOp,symbol,R,(twoBand_resolvent_inverse hm _ _).2]
    · simp [A,C,diagOp,h]
  have hu : IsUnit (flatten S A) := (show IsUnit A from ⟨⟨A,C,ha,hb⟩,rfl⟩).map (flatten S)
  refine ⟨hu,?_⟩
  change Ring.inverse (flatten S A) = flatten S C
  exact hu.mul_left_cancel (by rw [Ring.mul_inverse_cancel _ hu,←map_mul,ha,map_one])
end UV.SectorPlane.RelativeOrbit
