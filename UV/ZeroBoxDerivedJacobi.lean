import UV.ZeroBoxDerivedSupport
import UV.ZeroBoxDerivedJets

/-! The labelled word expansion computes the actual mixed derivative
of the determinant's hopping variation at an invertible pencil.
Contacts with distinct multiplicities and the distinguished root
come from the Jacobi formula itself. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped ContDiff Matrix.Norms.L2Operator
variable {L P ι : Type*}

def tag (z : L → P) : CTVariation L → CTVariation P
  | .root vs => .root (vs.map z)
  | .insert v vs p => .insert (z v) (vs.map z) (tag z p)
  | .add p q => .add (tag z p) (tag z q)
  | .neg p => .neg (tag z p)

theorem tag_diff (z : L → P) (i : L) (p : CTVariation L) :
    tag z (p.diff i)=(tag z p).diff (z i) := by
  induction p <;> simp_all only [tag,CTVariation.diff,List.map_nil,List.map_cons]

theorem tag_mixed (z : L → P) (l : List L) :
    tag z (.mixed l)=.mixed (l.map z) := by
  induction l with
  | nil => rfl
  | cons i is ih => rw [List.map_cons,CTVariation.mixed,CTVariation.mixed,tag_diff,ih]

variable {A : Type*} [Ring A]

def product (R : A) (D T : Multiset L → A) : Word L → A
  | [] => 0
  | [a] => R*T a
  | a::b::l => R*D a*product R D T (b::l)

theorem product_cons (R : A) (D T : Multiset L → A) (a : Multiset L)
    {l : Word L} (hl : l≠[]) :
    product R D T (a::l)=R*D a*product R D T l := by
  cases l with
  | nil => contradiction
  | cons => rfl

def act (x : A) : A →+ A where
  toFun y := x*y
  map_zero' := mul_zero _
  map_add' := mul_add _

theorem collect_product {p : CTVariation L} {m} (h : Uses p m)
    (R : A) (D T : Multiset L → A) (a : Multiset L) :
    collect (before a (product R D T)) p=R*D a*collect (product R D T) p := by
  exact (h.map (act (R*D a)) _ _ fun _ hl => (product_cons R D T a hl.ne).symm).symm

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι] [DecidableEq ι]
theorem exact_words {D T : P → Matrix ι ι ℂ}
    (hd : ContDiff ℝ ∞ D) (ht : ContDiff ℝ ∞ T)
    (z : L → P) (x : P) {p : CTVariation L} {m} (h : Uses p m) :
    collect (product (D x)⁻¹ (moment D x z) (moment T x z)) p =
      (tag z p).eval D T x := by
  induction h with
  | root vs => rw [collect,product,moment_list ht,tag,CTVariation.eval]
  | insert v vs h ih =>
    rw [collect,collect_product h,moment_list hd,ih,tag,CTVariation.eval,List.map_cons]
  | add _ _ ih hk => rw [collect,tag,CTVariation.eval,ih,hk]
  | neg _ ih => rw [collect,tag,CTVariation.eval,ih]

theorem jacobi_words {D T : P → Matrix ι ι ℂ}
    (hd : ContDiff ℝ ∞ D) (ht : ContDiff ℝ ∞ T)
    (z : L → P) (x : P) (l : List L) (hu : IsUnit (D x)) :
    ctJet (l.map z) (ctJacobi D T) x =
      (collect (product (D x)⁻¹ (moment D x z) (moment T x z)) (.mixed l)).trace := by
  rw [exact_words hd ht z x (uses_mixed l),tag_mixed,ctJacobi_mixed hd ht _ hu]

end UV.BoxLimit.Source
