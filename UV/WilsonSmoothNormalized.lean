import UV.WilsonSmoothSource

/-! A single absolutely summable normalized coefficient. Each occurrence
of a vacuum graph in a denominator subtraction has its own carrier slots.
The coefficient of the normalized sum includes the outer Taylor factorial. -/
noncomputable section
namespace UV.WilsonCharge.Bare
open Classical Finset MeasureTheory Filter UV.ExtendCurvaturePotential UV.FurtherCurvatureShell

structure Family where
  idx : Type
  [count : Countable idx]
  term : idx→ℂ
attribute [instance] Family.count

namespace Family

def sums (s : Family) (v : ℂ) := Summable (fun i => ‖s.term i‖) ∧ HasSum s.term v

def constant (c : ℂ) : Family := { idx := Unit, term := fun _ => c }
def add (p q : Family) : Family := { idx := p.idx ⊕ q.idx, term := Sum.elim p.term q.term }
def mul (p q : Family) : Family :=
  { idx := p.idx × q.idx, term := fun i => p.term i.1*q.term i.2 }

theorem sums.const (c : ℂ) : (constant c).sums c := ⟨by change Summable (fun _ : Unit => ‖c‖); exact .of_finite,by simp [constant]⟩
variable {p q : Family} {v w : ℂ}
theorem sums.add (h : p.sums v) (k : q.sums w) : (p.add q).sums (v+w) :=
  ⟨Summable.sum _ h.1 k.1,HasSum.sum h.2 k.2⟩

theorem sums.mul (h : p.sums v) (k : q.sums w) : (p.mul q).sums (v*w) := by
  have product := h.2.mul k.2 (summable_mul_of_summable_norm h.1 k.1)
  exact ⟨product.summable.norm,product⟩

def plus : List Family → Family
  | [] => constant 0
  | p::s => p.add (plus s)
def times : List Family → Family
  | [] => constant 1
  | p::s => p.mul (times s)
def total {I : Type} [Fintype I] (p : I→Family) := plus (univ.toList.map p)
def joint {I : Type} [Fintype I] (p : I→Family) := times (univ.toList.map p)

variable {I : Type} [Fintype I] {P : I→Family} {f : I→ℂ}

theorem sums.total (h : ∀ i,(P i).sums (f i)) : (Family.total P).sums (∑ i,f i) := by
  have a (l : List I) : (plus (l.map P)).sums (l.map f).sum := by
    induction l with
    | nil => exact sums.const 0
    | cons i l ih => exact (h i).add ih
  simpa only [Finset.sum_map_toList] using a univ.toList

theorem sums.joint (h : ∀ i,(P i).sums (f i)) : (Family.joint P).sums (∏ i,f i) := by
  have a (l : List I) : (times (l.map P)).sums (l.map f).prod := by
    induction l with
    | nil => exact sums.const 1
    | cons i l ih => exact (h i).mul ih
  simpa only [Finset.prod_map_toList] using a univ.toList

variable [DecidableEq I]
def label (A : I→ℕ→Family) : ℕ→(I→ℕ)→Family
  | 0,c => joint fun i => A i (c i)
  | n+1,c => total fun i => label A n (Function.update c i (c i+1))

theorem sums.label {A : I→ℕ→Family} {f : I→ℕ→ℂ} (h : ∀ i k,(A i k).sums (f i k))
    (p : ℕ) (c : I→ℕ) : (Family.label A p c).sums (placeMarks f p c) := by
  induction p generalizing c with
  | zero => exact sums.joint fun i => h i (c i)
  | succ p ih => exact sums.total fun i => ih (Function.update c i (c i+1))

end Family

variable {b : ℕ} (t : Boundary b) (L : Law) {m w : ℝ} (hm : 0<m) (hw : 0≤w)
variable {J : Type} [Fintype J] [DecidableEq J]

def raw (m w : ℝ) (u v : J→ChargedSpace) (p : ℕ) : Family :=
  { idx := (graphs m w u v p).idx, term := (graphs m w u v p).amplitude t L }

def subtractions (m w : ℝ) (p : ℕ) : Family :=
  Family.total fun c : OrderedFinpartition p =>
    (Family.joint fun j => raw noTests L m w empty empty (c.partSize j)).mul
      (Family.constant (((-1:ℝ)^c.length*(c.length.factorial:ℝ)*vacuumSum L m w 0^(-1-(c.length:ℤ)) : ℝ):ℂ))

def normalized (m w : ℝ) (u v : J→ChargedSpace) (p : ℕ) : Family :=
  (Family.constant ((p.factorial:ℂ)⁻¹)).mul
    (Family.label (fun i : Bool => if i then raw t L m w u v else subtractions L m w) p 0)

include hm hw in
theorem raw_sums (u v : J→ChargedSpace) (p : ℕ) :
    (raw t L m w u v p).sums (bareSum t L m w u v p) := by
  have a := (bare_average t L hm hw u v p).2.1
  exact ⟨a,a.of_norm.hasSum⟩

include hm hw in
theorem subtractions_sums (real_vacuum : ∀ k,bareSum noTests L m w empty empty k =
    (vacuumSum L m w k:ℂ)) (p : ℕ) :
    (subtractions L m w p).sums (reciprocalPartitionOrder (vacuumSum L m w) p : ℂ) := by
  unfold subtractions reciprocalPartitionOrder
  simp only [Complex.ofReal_sum]
  apply Family.sums.total
  intro c
  simp only [Complex.ofReal_mul,Complex.ofReal_prod]
  apply Family.sums.mul _ (Family.sums.const _)
  apply Family.sums.joint
  intro i
  rw [←real_vacuum]
  exact raw_sums noTests L hm hw empty empty _

include hm hw in
theorem normalized_sums (real_vacuum : ∀ k,bareSum noTests L m w empty empty k =
    (vacuumSum L m w k:ℂ)) (u v : J→ChargedSpace) (p : ℕ) :
    (normalized t L m w u v p).sums (coefficient t L m w u v p) := by
  unfold normalized coefficient normalizedElectricOrder
  rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
  apply Family.sums.mul (Family.sums.const _)
  apply Family.sums.label
  intro i k
  cases i
  · exact subtractions_sums L hm hw real_vacuum k
  · exact raw_sums t L hm hw u v k

end UV.WilsonCharge.Bare
