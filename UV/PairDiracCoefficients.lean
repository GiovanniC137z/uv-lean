import UV.PairDiracWords

/-! S is a set of distinct source labels, not a set of momenta.
Labels can carry equal momenta. The recursion is the coefficient
equation after multiplying on the left by the first Dirac factor. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι : Type} [DecidableEq ι]
def chooseLine (z : Line) (c : Bool) := if c then fixed else z
def grade : List Bool → ℕ
  | [] => 0
  | c::cs => (if c then 1 else 0)+grade cs

def packet : List Bool := [false,true,true,true,true,true]
theorem packet_grade : grade packet=5 := by decide

def walk (M : Finset ι) (q : ι → Momentum) (i : ι) (f : Momentum → Spin) (k : Momentum) :=
  if i∈M then f (k+q i)-f k else f (k+q i)

def jet (z : Line) (u q : ι → Momentum) (M : Finset ι) :
    List Bool → Finset ι → Momentum → Spin
  | [], S, _ => if S=∅ then 1 else 0
  | c::cs,S,k => kernel (chooseLine z c) k *
    (jet z u q M cs S k + ∑ i∈S.attach, diracSlash (u i.val) *
      walk M q i.val (jet z u q M (c::cs) (S.erase i.val)) k)
termination_by cs S _ => cs.length+S.card
decreasing_by
  all_goals simp only [List.length_cons]
  all_goals first | omega | exact Nat.add_lt_add_left (Finset.card_erase_lt_of_mem i.property) _

theorem jet_cons (z : Line) (u q : ι → Momentum) (M : Finset ι)
    (c : Bool) (cs : List Bool) (S : Finset ι) (k : Momentum) :
    jet z u q M (c::cs) S k = kernel (chooseLine z c) k *
      (jet z u q M cs S k + ∑ i∈S, diracSlash (u i) *
        walk M q i (jet z u q M (c::cs) (S.erase i)) k) := by
  rw [jet]
  congr 2
  exact Finset.sum_attach S (fun i => diracSlash (u i) *
    walk M q i (jet z u q M (c::cs) (S.erase i)) k)

theorem step (z : Line) (u q : ι → Momentum) (M : Finset ι)
    (c : Bool) (cs : List Bool) (S : Finset ι) (k : Momentum) :
    gap (chooseLine z c) k * jet z u q M (c::cs) S k =
      jet z u q M cs S k+∑ i∈S,diracSlash (u i)*walk M q i
        (jet z u q M (c::cs) (S.erase i)) k := by
  rw [jet_cons,← mul_assoc,gap_kernel,one_mul]

theorem jet_induct (P : List Bool → Finset ι → Prop)
    (start : ∀ S,P [] S)
    (stepper : ∀ c cs S,P cs S → (∀ i∈S,P (c::cs) (S.erase i)) → P (c::cs) S)
    (cs : List Bool) (S : Finset ι) : P cs S := by
  induction cs generalizing S with
  | nil => exact start _
  | cons c cs ih =>
    refine Finset.strongInductionOn S ?_
    intro T h
    exact stepper c cs T (ih T) (fun i hi => h _ (Finset.erase_ssubset hi))

theorem empty_walk (M : Finset ι) (i : ι) (q : ι → Momentum) (h : i∉M)
    (f : Momentum → Spin) (k : Momentum) :
    walk M q i f k=f (k+q i) := if_neg h

end UV.PairPlane.Diagonal
