import UV.PairDiracSpectral

/-! A finite set of Fourier modes with its four-component spin
fiber. Both the free symbol and each Fourier source act on the
same Hilbert space. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
open Classical
variable {K : Type} [Fintype K] [DecidableEq K]

abbrev Grid (K : Type) := Mat (K × Fin 4)

def slot (A : Grid K) (i j : K) := Matrix.of (fun a b : Fin 4 => A (i,a) (j,b))

def grid (p : K → Momentum) : Grid K :=
  Matrix.of fun i j => if i.1=j.1 then diracSlash (p i.1) i.2 j.2 else 0

def vertex (p : K → Momentum) (q u : Momentum) : Grid K :=
  Matrix.of fun i j => if p j.1=p i.1+q then diracSlash u i.2 j.2 else 0

omit [Fintype K] in
theorem grid_hermitian (p : K → Momentum) : IsHermitian (grid p) := by
  change (grid p)ᴴ=grid p
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [Matrix.conjTranspose_apply,grid,of_apply]
  by_cases h : i=j
  · subst j
    simp only [if_true]
    exact congrFun (congrFun (slash_star (p i)) a) b
  · simp only [if_neg h,if_neg (Ne.symm h),star_zero]

omit [Fintype K] in
theorem slot_one (i j : K) :
    slot (1 : Grid K) i j=if i=j then 1 else 0 := by
  ext a b
  by_cases h : i=j
  · subst j;simp [slot,Matrix.one_apply]
  · simp [slot,h]

omit [Fintype K] in
theorem slot_const (p : K → Momentum) (z : Line) (i j : K) :
    slot (blockGap z (grid p)) i j=if i=j then gap z (p i) else 0 := by
  ext a b
  by_cases h : i=j
  · subst j;simp [slot,blockGap,grid,gap,Matrix.one_apply]
  · simp [slot,blockGap,grid,h]

omit [Fintype K] [DecidableEq K] in
theorem slot_vertex (p : K → Momentum) (q u : Momentum) (i j : K) :
    slot (vertex p q u) i j=if p j=p i+q then diracSlash u else 0 := by
  by_cases h : p j=p i+q <;> ext a b <;> simp [slot,vertex,h]

omit [DecidableEq K] in
theorem slot_mul (A B : Grid K) (i j : K) :
    slot (A*B) i j=∑ k,slot A i k*slot B k j := by
  ext a b
  simp only [Matrix.sum_apply,slot,of_apply,Matrix.mul_apply,Fintype.sum_prod_type]

theorem apply_gap (p : K → Momentum) (z : Line) (A : Grid K) (i j : K) :
    slot (blockGap z (grid p)*A) i j=gap z (p i)*slot A i j := by
  simp [slot_mul,slot_const,ite_mul]

theorem apply_vertex {p : K → Momentum} (hp : Function.Injective p)
    (q u : Momentum) (A : Grid K) {i l : K} (j : K) (h : p l=p i+q) :
    slot (vertex p q u*A) i j=diracSlash u*slot A l j := by
  simp [slot_mul,slot_vertex,←h,hp.eq_iff,ite_mul]

end UV.PairPlane.Diagonal
