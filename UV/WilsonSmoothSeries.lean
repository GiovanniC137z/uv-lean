import UV.WilsonSmoothTerms

/-! Simultaneous charged Fourier-spin sums. Absolute mass is controlled
in every finite moment, so mixed products share the same probability
space, including when open and closed words use coincident marks. -/
noncomputable section
namespace UV.WilsonCharge.Bare
open Classical Finset MeasureTheory Filter UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ENNReal

structure Law where
  d : ℝ
  hd : 0 < d
  η : Measure Lengths
  [hp : IsProbabilityMeasure η]
  ν : Measure PhotonSample
  [hq : IsProbabilityMeasure ν]
  Z : Field
  hZ : Measurable (Function.uncurry Z)
  field : IsIntervalField ν Z

attribute [instance] Law.hp Law.hq
def Law.μ (L : Law) : Measure PreparedSample := ((normalizedReturn L.d).prod L.η).prod L.ν

instance (L : Law) : IsProbabilityMeasure L.μ := by
  letI := normalized_return_probability L.hd
  unfold Law.μ
  infer_instance

variable {L : Law}
def Moments (L : Law) (B : PreparedSample→ℝ) := ∀ n : ℕ,MemLp B n L.μ

theorem Moments.const (L : Law) (B : ℝ) : Moments L (fun _ => B) := fun _ => memLp_const _

theorem Moments.add {B D} (b : Moments L B) (d : Moments L D) : Moments L (B+D) :=
  fun n => (b n).add (d n)

theorem Moments.mul {B D} (b : Moments L B) (d : Moments L D) : Moments L (B*D) := by
  intro n
  haveI : ENNReal.HolderTriple (↑(2*n:ℕ)) (↑(2*n:ℕ)) (↑n) := by
    constructor
    rw [Nat.cast_mul,Nat.cast_ofNat,←two_mul,ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ←mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
  exact (d (2*n)).mul (b (2*n))

theorem Moments.prod {I : Type} [Fintype I] {B : I → PreparedSample → ℝ} (b : ∀ i,Moments L (B i)) :
    Moments L (fun y => ∏ i,B i y) := by
  suffices ∀ s : Finset I, Moments L (fun y => ∏ i∈s,B i y) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Moments.const L 1
  | @insert i s hi ih => simpa only [prod_insert hi,Pi.mul_def] using (b i).mul ih

structure Series where
  idx : Type
  [count : Countable idx]
  route : idx → Poly
attribute [instance] Series.count

namespace Series

def term (P : Series) (Z : Field) (i : P.idx) := (P.route i).read Z

def sound (L : Law) (P : Series) (F : PreparedSample→ℂ) :=
  (∀ i,(P.route i).regular) ∧ ∃ b, Moments L b ∧ ∀ᵐ y ∂L.μ,
    Summable (fun i => ‖P.term L.Z i y‖) ∧
      (∑' i, ‖P.term L.Z i y‖) ≤ b y ∧ HasSum (fun i => P.term L.Z i y) (F y)

def single (p : Poly) : Series := { idx := Unit, route := fun _ => p }
def constant (c : ℂ) := single (Poly.constant c)
def add (P Q : Series) : Series := { idx := P.idx ⊕ Q.idx, route := Sum.elim P.route Q.route }
def mul (P Q : Series) : Series :=
  { idx := P.idx × Q.idx, route := fun i => (P.route i.1).mul (Q.route i.2) }

variable {P Q : Series} {F G : PreparedSample→ℂ}
theorem sound.congr (h : sound L P F) (e : F =ᵐ[L.μ] G) : sound L P G := by
  obtain ⟨r,b,m,u⟩ := h
  refine ⟨r,b,m,?_⟩
  filter_upwards [u,e] with y h eq
  rw [←eq]; exact h

theorem sound.single {p : Poly} (r : p.regular)
    {b} (m : Moments L b) (cap : ∀ᵐ y ∂L.μ,‖p.read L.Z y‖ ≤ b y) :
    sound L (Series.single p) (p.read L.Z) := by
  refine ⟨fun _ => r,b,m,?_⟩
  filter_upwards [cap] with y hy
  simp only [term,Series.single]
  exact ⟨.of_finite,by simpa using hy,by simp⟩

theorem sound.coeff {w} (L : Law) (r : Bounded w) :
    sound L (Series.single (Poly.coeff w)) (fun y => w y.1) := by
  obtain ⟨C,b⟩ := r.2
  refine (sound.single (Poly.regular.coeff r) (Moments.const L C) ?_).congr ?_
  · exact .of_forall fun y => by simpa only [Poly.coeff_read] using b y.1
  · exact .of_forall fun y => Poly.coeff_read _ _ _

theorem sound.const (L : Law) (c : ℂ) : sound L (constant c) (fun _ => c) :=
  sound.coeff L (Bounded.const c)

theorem sound.add (h : sound L P F) (k : sound L Q G) : sound L (P.add Q) (F+G) := by
  obtain ⟨r,b,m,u⟩ := h
  obtain ⟨s,c,l,v⟩ := k
  refine ⟨Sum.rec r s,b+c,m.add l,?_⟩
  filter_upwards [u,v] with y hy ky
  have z : HasSum (fun i => ‖(P.add Q).term L.Z i y‖) ((∑' i,‖P.term L.Z i y‖)+(∑' i,‖Q.term L.Z i y‖)) :=
    HasSum.sum hy.1.hasSum ky.1.hasSum
  exact ⟨z.summable,z.tsum_eq.trans_le (add_le_add hy.2.1 ky.2.1),HasSum.sum hy.2.2 ky.2.2⟩

private theorem mass_mul {I J : Type} {f : I → ℂ} {g : J → ℂ} {b c : ℝ} {u v : ℂ}
    (h : Summable (fun i => ‖f i‖) ∧ (∑' i,‖f i‖) ≤ b ∧ HasSum f u)
    (k : Summable (fun i => ‖g i‖) ∧ (∑' i,‖g i‖) ≤ c ∧ HasSum g v) :
    Summable (fun i : I×J => ‖f i.1‖*‖g i.2‖) ∧
    (∑' i : I×J,‖f i.1‖*‖g i.2‖) ≤ b*c ∧ HasSum (fun i : I×J => f i.1 * g i.2) (u*v) := by
  have z := h.1.hasSum.mul k.1.hasSum (h.1.mul_of_nonneg k.1
    (fun i => norm_nonneg (f i)) (fun i => norm_nonneg (g i)))
  exact ⟨z.summable,z.tsum_eq.trans_le (mul_le_mul h.2.1 k.2.1 (tsum_nonneg fun i => norm_nonneg (g i))
    ((tsum_nonneg fun i => norm_nonneg (f i)).trans h.2.1)),
    h.2.2.mul k.2.2 (summable_mul_of_summable_norm h.1 k.1)⟩

set_option maxHeartbeats 500000 in
theorem sound.mul (h : sound L P F) (k : sound L Q G) : sound L (P.mul Q) (F*G) := by
  obtain ⟨r,b,m,u⟩ := h
  obtain ⟨s,c,l,v⟩ := k
  refine ⟨fun i => (r i.1).mul (s i.2),b*c,m.mul l,?_⟩
  filter_upwards [u,v] with y hy ky
  simp only [Series.mul,term,Poly.mul_read,norm_mul]
  exact mass_mul (f:=fun i => P.term L.Z i y) (g:=fun i => Q.term L.Z i y) hy ky

def plus : List Series → Series
  | [] => constant 0
  | p::s => p.add (plus s)
def times : List Series → Series
  | [] => constant 1
  | p::s => p.mul (times s)
def total {I : Type} [Fintype I] (p : I→Series) := plus (univ.toList.map p)
def joint {I : Type} [Fintype I] (p : I→Series) := times (univ.toList.map p)

theorem sound.plus {I : Type} {p : I→Series} {f : I→PreparedSample→ℂ} (h : ∀ i,sound L (p i) (f i))
    (s : List I) : sound L (Series.plus (s.map p)) (fun y => (s.map (fun i => f i y)).sum) := by
  induction s with
  | nil => exact sound.const L 0
  | cons i s ih => exact (h i).add ih

theorem sound.times {I : Type} {p : I→Series} {f : I→PreparedSample→ℂ} (h : ∀ i,sound L (p i) (f i))
    (s : List I) : sound L (Series.times (s.map p)) (fun y => (s.map (fun i => f i y)).prod) := by
  induction s with
  | nil => exact sound.const L 1
  | cons i s ih => exact (h i).mul ih

theorem sound.total {I : Type} [Fintype I] {p : I→Series} {f : I→PreparedSample→ℂ}
    (h : ∀ i,sound L (p i) (f i)) : sound L (Series.total p) (fun y => ∑ i,f i y) := by
  simpa only [Finset.sum_map_toList] using sound.plus h univ.toList

theorem sound.joint {I : Type} [Fintype I] {p : I→Series} {f : I→PreparedSample→ℂ}
    (h : ∀ i,sound L (p i) (f i)) : sound L (Series.joint p) (fun y => ∏ i,f i y) := by
  simpa only [Finset.prod_map_toList] using sound.times h univ.toList

end Series
end UV.WilsonCharge.Bare
