import UV.CTFinishJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import UV.ZeroBoxSegment
import UV.ZeroBoxMatch
import UV.ZeroBoxPlace
import UV.ZeroBoxCollapse
import UV.ZeroBoxExpression
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import UV.CTRootedSource
import Mathlib.Analysis.Complex.RealDeriv
import UV.CTFinishPrepared
import UV.ZeroBoxThermodynamic
import UV.ZeroBoxFourier

/-! Mixed source variations with labelled incident legs. A contact is
an unordered multiset of labels. The sequence of contacts is ordered,
including the distinguished final hopping contact. No commutativity of
the actual charged matrices is used. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

variable {L A : Type*} [AddCommGroup A]

abbrev Word (L : Type*) := List (Multiset L)

def before (a : Multiset L) (F : Word L → A) (l : Word L) := F (a::l)

/-- Differentiating an inverse creates a new contact, with a minus sign.
Differentiating the vertex itself enlarges the existing contact. -/
def mark (i : L) (F : Word L → A) : Word L → A
  | [] => 0
  | a::l => -F ({i}::a::l) + F ((i ::ₘ a)::l) + mark i (before a F) l

def collect (F : Word L → A) : CTVariation L → A
  | .root vs => F [↑vs]
  | .insert v vs p => collect (before (↑(v::vs)) F) p
  | .add p q => collect F p + collect F q
  | .neg p => -collect F p

def combine (F G H : Word L → A) (l : Word L) := -F l+G l+H l

theorem collect_combine (p : CTVariation L) (F G H : Word L → A) :
    collect (combine F G H) p= -collect F p+collect G p+collect H p := by
  induction p generalizing F G H with
  | root => rfl
  | insert v vs p ih => exact ih _ _ _
  | add p q ha hb => simp only [collect,ha,hb];abel
  | neg p ha => simp only [collect,ha];abel

theorem mark_combine (i : L) (l : Word L) (F G H : Word L → A) :
    mark i (combine F G H) l= -mark i F l+mark i G l+mark i H l := by
  induction l generalizing F G H with
  | nil => simp [mark]
  | cons a l ih =>
    rw [mark,show before a (combine F G H)=combine (before a F) (before a G) (before a H)
      from rfl,ih]
    simp only [mark]
    simp only [combine]
    abel

theorem before_mark (i : L) (a : Multiset L) (F : Word L → A) :
    before a (mark i F) =
      combine (before a (before {i} F)) (before (i ::ₘ a) F) (mark i (before a F)) := by
  funext l
  rw [before,mark]
  rfl

theorem collect_diff (i : L) (p : CTVariation L) (F : Word L → A) :
    collect F (p.diff i)=collect (mark i F) p := by
  induction p generalizing F with
  | root vs => simp [CTVariation.diff,collect,before,mark]
  | insert v vs p ih =>
    rw [CTVariation.diff,collect,collect,collect,collect,collect,collect,collect,ih,
      collect,before_mark,collect_combine,add_assoc,Multiset.coe_singleton,Multiset.cons_coe]
  | add p q ha hb => simp only [CTVariation.diff,collect,ha,hb]
  | neg p ha => simp only [CTVariation.diff,collect,ha]

theorem mark_commute (i j : L) (F : Word L → A) :
    mark i (mark j F)=mark j (mark i F) := by
  funext l
  induction l generalizing F with
  | nil => rfl
  | cons a l ih =>
    change before a (mark i (mark j F)) l=before a (mark j (mark i F)) l
    simp only [before_mark,before,mark_combine,mark]
    rw [ih (before a F),Multiset.cons_swap i j]
    have he : i ::ₘ ({j} : Multiset L)=j ::ₘ ({i} : Multiset L) :=
      Multiset.cons_swap i j 0
    rw [he]
    abel

theorem collect_mixed {u v : List L} (hp : u.Perm v) (F : Word L → A) :
    collect F (.mixed u)=collect F (.mixed v) := by
  induction hp generalizing F with
  | nil => rfl
  | cons i h ih => rw [CTVariation.mixed,CTVariation.mixed,collect_diff,collect_diff,ih]
  | swap i j l => simp only [CTVariation.mixed,collect_diff];rw [mark_commute i j]
  | trans _ _ h k => exact (h F).trans (k F)

end UV.BoxLimit.Source

end

/-! Every branch of a mixed variation has the same multiset of marks.
A single distinct label therefore occurs on exactly one contact in
each term, including terms with repeated directions. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

variable {L A B : Type*} [AddCommGroup A] [AddCommGroup B]

inductive Uses : CTVariation L → Multiset L → Prop
  | root (vs : List L) : Uses (.root vs) vs
  | insert (v : L) (vs : List L) {p m} : Uses p m →
      Uses (.insert v vs p) ((v ::ₘ (vs:Multiset L))+m)
  | add {p q m} : Uses p m → Uses q m → Uses (.add p q) m
  | neg {p m} : Uses p m → Uses (.neg p) m

theorem Uses.diff {p : CTVariation L} {m : Multiset L} (h : Uses p m) (i : L) :
    Uses (p.diff i) (i ::ₘ m) := by
  induction h with
  | root vs =>
    rw [CTVariation.diff]
    exact .add (.neg (by simpa using Uses.insert i [] (.root vs))) (.root (i::vs))
  | insert v vs h ih =>
    rw [CTVariation.diff]
    refine .add (.neg ?_) (.add ?_ ?_)
    · simpa using Uses.insert i [] (Uses.insert v vs h)
    · simpa only [←Multiset.cons_coe,Multiset.cons_add] using Uses.insert i (v::vs) h
    · simpa only [Multiset.add_cons] using Uses.insert v vs ih
  | add _ _ ha hb => exact .add ha hb
  | neg _ ih => exact .neg ih

theorem uses_mixed (us : List L) : Uses (.mixed us) us := by
  induction us with
  | nil => exact .root []
  | cons i is ih => exact ih.diff i

inductive Valid : Word L → Multiset L → Prop
  | root (a : Multiset L) : Valid [a] a
  | insert {a : Multiset L} {l m} : a≠0 → Valid l m → Valid (a::l) (a+m)

theorem Valid.ne {l : Word L} {m} (h : Valid l m) : l≠[] := by
  cases h <;> simp

theorem Valid.mass {l : Word L} {m} (h : Valid l m) : l.sum=m := by
  induction h with
  | root => simp
  | insert _ _ ih => simp [ih]

variable {p : CTVariation L} {m : Multiset L}

theorem Uses.lift (h : Uses p m) (P : A → Prop)
    (ha : ∀ {x y},P x → P y → P (x+y)) (hn : ∀ {x},P x → P (-x))
    (F : Word L → A) (hw : ∀ l,Valid l m → P (F l)) : P (collect F p) := by
  induction h generalizing F with
  | root vs => exact hw _ (.root _)
  | insert v vs _ ih =>
    apply ih (before (↑(v::vs)) F)
    intro l h
    exact hw _ (.insert (by simp) h)
  | add _ _ h k => exact ha (h F hw) (k F hw)
  | neg _ h => exact hn (h F hw)

theorem Uses.map (h : Uses p m) (D : A →+ B)
    (F : Word L → A) (G : Word L → B)
    (hw : ∀ l,Valid l m → D (F l)=G l) : D (collect F p)=collect G p := by
  induction h generalizing F G with
  | root vs => exact hw _ (.root _)
  | insert v vs _ ih =>
    apply ih (before (↑(v::vs)) F) (before (↑(v::vs)) G)
    intro l h
    exact hw _ (.insert (by simp) h)
  | add _ _ h k => rw [collect,collect,map_add,h F G hw,k F G hw]
  | neg _ h => rw [collect,collect,map_neg,h F G hw]

end UV.BoxLimit.Source

end

/-! Replacing the labels of a contact by a multiset is exact for
smooth sources. This does not permute different inverse factors. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped ContDiff
open private ct_smooth_line from UV.CTFinishJets

variable {P E L : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {f : P → E}

theorem jet_first (hf : ContDiff ℝ ∞ f) (v : P) (l : List P) :
    ctJet (v::l) f = fun x => fderiv ℝ (ctJet l f) x v := by
  funext x
  exact (ct_smooth_line (ctJet_smooth hf l) x v).deriv

theorem jet_two (hf : ContDiff ℝ ∞ f) (v w : P) (l : List P) (x : P) :
    ctJet (v::w::l) f x = fderiv ℝ (fderiv ℝ (ctJet l f)) x v w := by
  let D := ContinuousLinearMap.apply ℝ E w
  have hh : ContDiff ℝ ∞ (fderiv ℝ (ctJet l f)) :=
    (ctJet_smooth hf l).fderiv_right (by simp)
  have h := D.hasFDerivAt.comp x ((hh.differentiable (by simp)) x).hasFDerivAt
  rw [jet_first hf,jet_first hf]
  change fderiv ℝ (D ∘ fderiv ℝ (ctJet l f)) x v=_
  rw [h.fderiv]
  rfl

theorem jet_perm (hf : ContDiff ℝ ∞ f) {l k : List P} (hp : l.Perm k) :
    ctJet l f=ctJet k f := by
  induction hp with
  | nil => rfl
  | cons v _ ih => rw [jet_first hf,jet_first hf,ih]
  | swap v w l =>
    funext x
    rw [jet_two hf,jet_two hf]
    exact ((ctJet_smooth hf l).contDiffAt (x:=x)).isSymmSndFDerivAt (by
      simp
      exact (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))) w v
  | trans _ _ ih hi => exact ih.trans hi

def moment (f : P → E) (x : P) (z : L → P) (a : Multiset L) :=
  ctJet (a.toList.map z) f x

theorem moment_list (hf : ContDiff ℝ ∞ f) (x : P) (z : L → P) (l : List L) :
    moment f x z (↑l)=ctJet (l.map z) f x := by
  have hp : (l:Multiset L).toList.Perm l :=
    Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
  exact congrFun (jet_perm hf (hp.map z)) x

theorem moment_add_mark (hf : ContDiff ℝ ∞ f) (x : P) (z : L → P) (i : L)
    (a : Multiset L) :
    moment f x z (i ::ₘ a)=fderiv ℝ (fun y => moment f y z a) x (z i) := by
  induction a using Quotient.inductionOn with
  | h l =>
    change moment f x z (↑(i::l))=fderiv ℝ (fun y => moment f y z (↑l)) x (z i)
    simp only [moment_list hf,List.map_cons,jet_first hf]

end UV.BoxLimit.Source

end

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

end

/-! Affine routing is forced by the suffixes of the ordered list.
Every carrier receives the entire incident transfer. A contact
receives the downstream transfer and a separate fraction of each
transfer on that contact. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace
variable {L : Type}

abbrev Time := Icc (-1:ℝ) 1
abbrev Aux (L : Type) := Time × (L → ℝ)
abbrev Args (L : Type) := Aux L × (L → OSFourSpace)

def lapse (s : Aux L) := s.1.val

theorem lapse_abs (s : Aux L) : |lapse s|≤1 := abs_le.mpr s.1.property

theorem lapse_meas : Measurable (lapse (L:=L)) := measurable_subtype_coe.comp measurable_fst

def flux (q : L → V) (a : Multiset L) := (a.map q).sum

def slide (s : Aux L) (q : L → V) (a : Multiset L) :=
  flux (fun i => fraction (s.2 i) • q i) a

theorem flux_cons (q : L → V) (a : Multiset L) (i : L) :
    flux q (i ::ₘ a)=q i+flux q a := by simp [flux]

theorem flux_add (q : L → V) (a b : Multiset L) :
    flux q (a+b)=flux q a+flux q b := by simp [flux]

theorem flux_eq {q p : L → V} {a : Multiset L} (h : ∀ i∈a,q i=p i) :
    flux q a=flux p a := by
  unfold flux
  rw [Multiset.map_congr rfl h]

variable [Fintype L] [DecidableEq L]

theorem flux_count (q : L → V) (a : Multiset L) :
    flux q a=∑ i,(a.count i:ℝ) • q i := by
  induction a using Multiset.induction_on with
  | empty => simp [flux]
  | @cons i a ih =>
    simp only [flux_cons,ih,Multiset.count_cons,Nat.cast_add,add_smul,Finset.sum_add_distrib]
    rw [add_comm (q i)]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj;simp [hj]
    · simp

def carrierPath (a : Multiset L) : PathData (Aux L) L where
  offset _ := 0
  h := measurable_const
  ratio i _ := a.count i
  meas _ := measurable_const
  bound _ := ⟨_,fun _ => le_rfl⟩

def linkPath (b a : Multiset L) : PathData (Aux L) L where
  offset _ := 0
  h := measurable_const
  ratio i s := (b.count i:ℝ)+(a.count i:ℝ)*fraction (s.2 i)
  meas i := by unfold fraction;fun_prop
  bound i := by
    refine ⟨(b.count i:ℝ)+(a.count i:ℝ),fun s => (norm_add_le ..).trans ?_⟩
    rw [norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact add_le_add le_rfl (mul_le_of_le_one_right (Nat.cast_nonneg _) (fraction_bound _))

theorem carrier_vec (s : Aux L) (q : L → V) (a : Multiset L) :
    (carrierPath a).vec (s,q)=flux q a := by
  simp only [PathData.vec,carrierPath,zero_add,flux_count]

theorem link_vec (s : Aux L) (q : L → V) (b a : Multiset L) :
    (linkPath b a).vec (s,q)=flux q b+slide s q a := by
  simp only [PathData.vec,linkPath,zero_add,slide,flux_count,add_smul,mul_smul,Finset.sum_add_distrib]

theorem chart_sum (u v : V) :
    orderedPhotonChart (u+v)=orderedPhotonChart u + orderedPhotonChart v := by
  apply Prod.ext
  · simp [ordered_photon_chart_time]
  exact map_add spaceProjection u v

end UV.BoxLimit.Source

end

/-! A single frozen Wilson contact in three equivalent forms. Its
directions are unit spatial vectors. Permutation of the marks within
the contact follows from the symmetry of mixed source derivatives. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped ContDiff Matrix.Norms.L2Operator SchwartzMap
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
attribute [local instance] rootedSlotMeasurable rootedSlotBorel

abbrev Kind (L : Type) := L → Option (Fin 3)
def dir (u : Kind L) (i : L) := axis ((u i).getD 0)
def dirs (u : Kind L) (l : List L) (j : Fin l.length) := dir u (l.get j)
def vec (u : Kind L) (i : L) := (dir u i).val

variable (f : 𝓢(Spatial,Matrix ι ι ℂ)) (u : Kind L)

theorem directions_cons (i : L) (l : List L) :
    dirs u (i::l)=Fin.cons (dir u i) (dirs u l) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [dirs]
  | succ j => simp [dirs]

theorem list_jet (l : List L) (y : Spatial) :
    ctJet (l.map (vec u)) f y=jet f (dirs u l) y := by
  induction l generalizing y with
  | nil => simp [jet,ctJet]
  | cons i l ih =>
    rw [List.map_cons,ctJet,directions_cons]
    simp_rw [ih]
    simpa only [zero_smul,add_zero,vec] using (jet_step f (dirs u l) (dir u i) y 0).deriv

def symbol (a : Multiset L) (y : Spatial) := moment f y (vec u) a

theorem symbol_eq (a : Multiset L) (y : Spatial) :
    symbol f u a y=jet f (dirs u a.toList) y := list_jet f u _ _

theorem smooth_symbol (a : Multiset L) : ContDiff ℝ ∞ (symbol f u a) :=
  ctJet_smooth (f.smooth _) _

theorem symbol_cons (a : Multiset L) (i : L) (y : Spatial) :
    symbol f u (i ::ₘ a) y=fderiv ℝ (symbol f u a) y (vec u i) :=
  moment_add_mark (f.smooth _) y (vec u) i a

def frozen (a : Multiset L) (p : Spatial) : RootWilsonRoute Unit :=
  ⟨a.toList.length,dirs u a.toList,fun _ => p,fun _ _ => 0,measurable_const,
    fun _ => measurable_const⟩

theorem frozen_value (a : Multiset L) (p y : Spatial) :
    (frozen u a p).value f () y=symbol f u a (y+p) := by
  rw [symbol_eq]
  simp [frozen,RootWilsonRoute.value,gradedWilsonMark,jet]

theorem fresh_value (a : Multiset L) (i : L) (p y : Spatial) :
    (more (frozen u a p) (dir u i)).value f () y=symbol f u (i ::ₘ a) (y+p) := by
  have hx := along_wilson (frozen u a p) f () (dir u i) y 0
  rw [zero_smul,add_zero] at hx
  have hd : HasDerivAt (fun t : ℝ => symbol f u a (y+p+t • vec u i))
      (symbol f u (i ::ₘ a) (y+p)) 0 := by
    rw [symbol_cons]
    have h : HasDerivAt (fun t : ℝ => y+p+t • vec u i) (vec u i) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (vec u i)).const_add (y+p)
    simpa only [Function.comp_def,zero_smul,add_zero] using
      (((smooth_symbol f u a).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0 h
  simp only [frozen_value,add_right_comm y _ p] at hx
  exact hx.unique hd

theorem single_symbol (i : L) (y : Spatial) :
    symbol f u {i} y=fderiv ℝ f y (vec u i) := by
  change symbol f u (i ::ₘ 0) y=_
  rw [symbol_cons]
  have he : symbol f u 0=f := by
    funext x
    simp [symbol,moment,ctJet]
  rw [he]

end UV.BoxLimit.Source

end

/-! The normalizations are for stripped photon legs. A temporal
insertion of the pencil is minus the identity. Its common scalar
factor is external to the word. An unvaried marked root carries no
interpolation factor. Every other Wilson contact carries exactly one. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator SchwartzMap
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
variable (u : Kind L)

def spatial (a : Multiset L) : Prop := ∀ j∈a,u j≠none

open Classical in
def factor (r : ℝ) (a : Multiset L) (b : Word L) : ℂ :=
  if spatial u a then if b=[] then 1 else r
  else if b≠[] ∧ a.card=1 then -1 else 0

def bill (r : ℝ) : Word L → ℂ
  | [] => 1
  | a::l => factor u r a l * bill r l

def position (s : Aux L) (q : L → V) (a b : Multiset L) :=
  point (flux q b + slide s q a)

def drift (q : L → V) (a b : Multiset L) :=
  orderedPhotonChart (flux q (a+b))

open Classical in
def cell (s : Aux L) (q : L → V) (a b : Multiset L) : Block :=
  ⟨drift q a b,if spatial u a then some (frozen u a (position s q a b)) else none⟩

def layout (s : Aux L) (q : L → V) : Word L → List Block
  | [] => []
  | a::l => cell u s q a l.sum :: layout s q l

def paint (s : Aux L) (i : L) : Mark := match u i with
  | none => .time
  | some k => .space k (fraction (s.2 i))

theorem spatial_cons (i : L) (a : Multiset L) :
    spatial u (i ::ₘ a) ↔ u i≠none ∧ spatial u a := by
  simp [spatial]

theorem factor_one (r : ℝ) (i : L) {l : Word L} (hl : l≠[]) :
    factor u r {i} l=if u i=none then -1 else (r:ℂ) := by
  classical
  by_cases hi : u i=none <;> simp [factor,spatial,hi,hl]

theorem no_double_time (r : ℝ) {i : L} (hi : u i=none)
    {a : Multiset L} {l : Word L} (ha : l≠[] → a≠0) :
    factor u r (i ::ₘ a) l=0 := by
  have h : ¬spatial u (i ::ₘ a) := fun hh => ((spatial_cons u i a).mp hh).1 hi
  rw [factor,if_neg h,if_neg]
  rintro ⟨hl,hc⟩
  exact ha hl (by simpa using hc)

open Classical in
theorem factor_space (r : ℝ) {i : L} (hi : u i≠none) (a : Multiset L) (l : Word L) :
    factor u r (i ::ₘ a) l=if spatial u a then factor u r a l else 0 := by
  classical
  by_cases h : spatial u a
  · simp [factor,spatial_cons,hi,h]
  have hn : a≠0 := by rintro rfl;exact h (by simp [spatial])
  simp [factor,spatial_cons,hi,h,hn]

theorem drift_cons (q : L → V) (a b : Multiset L) (i : L) :
    drift q (i ::ₘ a) b=orderedPhotonChart (q i)+drift q a b := by
  rw [drift,Multiset.cons_add,flux_cons,chart_sum]
  rfl

theorem position_cons (s : Aux L) (q : L → V) (a b : Multiset L) (i : L) :
    position s q (i ::ₘ a) b =
      fraction (s.2 i) • point (q i)+position s q a b := by
  simp only [position,slide,flux_cons,add_left_comm (flux q b) (_ • _)]
  change spaceProjection _=_ • spaceProjection _+spaceProjection _
  rw [map_add,map_smul]

end UV.BoxLimit.Source

end

/-! An incoming photon translates exactly the prefix to its left.
This equality holds at each carrier momentum before any loop,
interpolation or chord integration. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
variable (H : RootedHopping ι) (m r : ℝ) (u : Kind L)
  (s : Aux L) (q : L → V) (x : RootMomentum)

theorem push_chart (p : V) : pushMode p x=x+orderedPhotonChart p := by
  rfl

theorem position_tail (a b : Multiset L) (i : L) :
    position s q a (i ::ₘ b)=point (q i)+position s q a b := by
  rw [position,flux_cons,add_assoc,position]
  exact map_add spaceProjection _ _

theorem drift_tail (a b : Multiset L) (i : L) :
    drift q a (i ::ₘ b)=orderedPhotonChart (q i)+drift q a b := by
  rw [drift,Multiset.add_cons,flux_cons,chart_sum]
  rfl

theorem shifted_vtx (a b : Multiset L) (i : L) :
    (cell u s q a (i ::ₘ b)).vtx H x.2 =
      (cell u s q a b).vtx H (pushMode (q i) x).2 := by
  classical
  by_cases ha : spatial u a
  · simp only [cell,if_pos ha,Block.vtx,frozen_value,position_tail,pushMode,
      Prod.snd_add,add_assoc]
  simp only [cell,if_neg ha,Block.vtx]

theorem shifted_block (a b : Multiset L) (i : L) :
    blockValue H m r (cell u s q a (i ::ₘ b)) x =
      blockValue H m r (cell u s q a b) (pushMode (q i) x) := by
  rw [blockValue,blockValue,shifted_vtx]
  congr 2
  change x+drift q a (i ::ₘ b)=pushMode (q i) x+drift q a b
  rw [drift_tail,push_chart,add_assoc]

theorem shifted_inverse (a b : Multiset L) (i : L) :
    x+(cell u s q (i ::ₘ a) b).shift =
      pushMode (q i) x+(cell u s q a b).shift := by
  change x+drift q (i ::ₘ a) b=pushMode (q i) x+drift q a b
  rw [drift_cons,push_chart,add_assoc]

theorem head_spatial (a b : Multiset L) (i : L) (hi : u i≠none) (ha : spatial u a) :
    (cell u s q (i ::ₘ a) b).vtx H x.2 =
      (cell u s q a b).fresh H (dir u i) (x.2+fraction (s.2 i) • point (q i)) := by
  classical
  have hc := (spatial_cons u i a).mpr ⟨hi,ha⟩
  simp only [cell,if_pos ha,if_pos hc,Block.vtx,Block.fresh,
    frozen_value,fresh_value,position_cons,add_assoc]

theorem head_temporal (a b : Multiset L) (ha : ¬spatial u a)
    (k : Fin 3) (y : Spatial) :
    (cell u s q a b).fresh H (axis k) y=0 := by
  simp only [cell,if_neg ha,Block.fresh]

theorem single_cell (i : L) (b : Multiset L) :
    x+(cell u s q {i} b).shift=pushMode (q i) x+orderedPhotonChart (flux q b) := by
  change x+drift q (i ::ₘ 0) b=_
  rw [drift_cons,drift,zero_add,push_chart,add_assoc]

theorem singleton_position (i : L) (b : Multiset L) :
    x.2+position s q {i} b =
      (x+orderedPhotonChart (flux q b)).2+fraction (s.2 i) • point (q i) := by
  simp only [position,slide,flux,Multiset.map_singleton,Multiset.sum_singleton]
  change x.2+spaceProjection (_+_) =
    x.2+spaceProjection _+_ • spaceProjection _
  rw [map_add,map_smul,add_assoc]

end UV.BoxLimit.Source

end

/-! The two product-rule terms at one seat. A new inverse insertion
has the minus sign of differentiation of an inverse. A new mark
on an existing Wilson contact has the original interpolation weight.
The temporal pencil has no higher contacts. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator SchwartzMap
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
variable (H : RootedHopping ι) (m r : ℝ) (u : Kind L) (s : Aux L)
  (q : L → V) (x : RootMomentum)

def inverseHit (p : V) (b : RootMomentum) (x : RootMomentum) : Mark → Mat
  | .time => H.inverse m r (pushMode p x+b)
  | .space k t => H.inverse m r (pushMode p x+b) *
      (H.negativeSymbolDerivative (0,(axis k).val)).eval r (x+b+(0,t • point p))

def vertexHit (p : V) (b : Block) (x : RootMomentum) : Mark → Mat
  | .time => 0
  | .space k t =>
      H.inverse m r (pushMode p x+b.shift) * b.fresh H (axis k) (x.2+t • point p)

theorem seat_sum (p : V) (b : Block) (a : Mark) :
    oneSeat H m r p b x a =
      inverseHit H m r p b.shift x a * blockValue H m r b x+vertexHit H m r p b x a := by
  cases a <;> simp only [inverseHit,vertexHit,oneSeat,blockValue,add_zero,mul_assoc]

theorem inverse_space {i : L} {k : Fin 3} (hi : u i=some k) (b : Multiset L) :
    (H.negativeSymbolDerivative (0,(axis k).val)).eval r
        (x+orderedPhotonChart (flux q b)+(0,fraction (s.2 i) • point (q i))) =
      -(r:ℂ) • (cell u s q {i} b).vtx H x.2 := by
  have ha : spatial u {i} := by simp [spatial,hi]
  simp only [cell,if_pos ha,Block.vtx,frozen_value,single_symbol,
    singleton_position,RootedHopping.negativeSymbolDerivative,RootedInsertion.eval,
    Complex.ofReal_zero,mul_zero,zero_smul,neg_zero,zero_add,
    SchwartzMap.neg_apply,SchwartzMap.pderivCLM_apply,Prod.snd_add,
    smul_neg,neg_smul,dir,vec,hi,Option.getD_some]

theorem inverse_slot (i : L) (l : Word L) (hl : l≠[]) :
    -(factor u r {i} l • blockValue H m r (cell u s q {i} l.sum) x) =
      inverseHit H m r (q i) (orderedPhotonChart (flux q l.sum)) x (paint u s i) := by
  rw [factor_one u r i hl,blockValue,single_cell]
  cases hi : u i with
  | none =>
    have ha : ¬spatial u {i} := by simp [spatial,hi]
    simp [paint,hi,inverseHit,cell,ha,Block.vtx]
  | some k =>
    simp only [paint,hi,reduceCtorEq,if_false,inverseHit,inverse_space H r u s q x hi,
      neg_smul,mul_neg,mul_smul_comm]

theorem vertex_slot (i : L) (a : Multiset L) (l : Word L) (ha : l≠[] → a≠0) :
    factor u r (i ::ₘ a) l • blockValue H m r (cell u s q (i ::ₘ a) l.sum) x =
      factor u r a l • vertexHit H m r (q i) (cell u s q a l.sum) x (paint u s i) := by
  cases hi : u i with
  | none => simp [no_double_time u r hi ha,paint,hi,vertexHit]
  | some k =>
    have hn : u i≠none := by simp [hi]
    rw [factor_space u r hn,blockValue,shifted_inverse]
    by_cases he : spatial u a
    · rw [if_pos he,head_spatial H u s q x a l.sum i hn he]
      simp only [paint,hi,vertexHit,dir,Option.getD_some]
    rw [if_neg he]
    simp only [zero_smul,paint,hi,vertexHit,head_temporal H u s q _ _ he,
      mul_zero,smul_zero]

end UV.BoxLimit.Source

end

/-! Marking one fresh label commutes with every additive evaluation.
The required identity is needed only on admissible words with the
enlarged multiset of incident labels. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

variable {L A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem mark_map {l : Word L} {m : Multiset L} (h : Valid l m)
    (i : L) (D : A →+ B) (F : Word L → A) (G : Word L → B)
    (he : ∀ k,Valid k (i ::ₘ m) → D (F k)=G k) :
    D (mark i F l)=mark i G l := by
  induction h generalizing F G with
  | root a =>
    have hv : Valid ({i}::[a]) (i ::ₘ a) := by
      simpa using Valid.insert (a:={i}) (by simp) (.root a)
    simp only [mark,map_add,map_neg,map_zero,he _ hv,he _ (.root (i ::ₘ a))]
  | @insert a l m ha h ih =>
    have hv : Valid ({i}::a::l) (i ::ₘ (a+m)) := by
      simpa using Valid.insert (a:={i}) (by simp) (.insert ha h)
    have hc : Valid ((i ::ₘ a)::l) (i ::ₘ (a+m)) := by
      rw [←Multiset.cons_add]
      exact .insert (by simp) h
    rw [mark,mark,map_add,map_add,map_neg,he _ hv,he _ hc]
    rw [ih (before a F) (before a G)]
    intro k hk
    exact he (a::k) (by rw [←Multiset.add_cons];exact .insert ha hk)

theorem Valid.actual {l : Word L} {m : Multiset L} (h : Valid l m) : Valid l l.sum :=
  h.mass.symm ▸ h

theorem Valid.tail {a : Multiset L} {l : Word L} {m} (h : Valid (a::l) m) :
    (l≠[] → a≠0) ∧ (l≠[] → Valid l l.sum) := by
  cases h with
  | root => simp
  | insert h k => exact ⟨fun _ => h,fun _ => k.actual⟩

end UV.BoxLimit.Source

end

/-! The full insertion rule on a routed word. The two terms on
the current block and the translated prefix of the recursive term
are derived from a single marked variation of the original word. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
variable (H : RootedHopping ι) (m r : ℝ) (u : Kind L) (s : Aux L)
  (q : L → V) (x : RootMomentum) (i : L)

def raw (l : Word L) : Mat :=
  bill u r l • concatenate H m r (layout u s q l) x

theorem raw_cons (a : Multiset L) (l : Word L) :
    raw H m r u s q x (a::l) =
      (factor u r a l • blockValue H m r (cell u s q a l.sum) x) * raw H m r u s q x l := by
  simp only [raw,bill,layout,concatenate,List.map_cons,List.prod_cons,
    smul_mul_assoc,mul_smul_comm,←mul_smul,mul_comm (factor u r a l) (bill u r l)]

theorem mark_before (a : Multiset L) (l : Word L) (h : l≠[] → Valid l l.sum) :
    mark i (before a (raw H m r u s q x)) l =
      (factor u r a l • blockValue H m r (cell u s q a l.sum) (pushMode (q i) x)) *
        mark i (raw H m r u s q x) l := by
  by_cases he : l=[]
  · subst l;simp [mark]
  let M := factor u r a l • blockValue H m r (cell u s q a l.sum) (pushMode (q i) x)
  symm
  refine mark_map (h he) i (act M) _ _ ?_
  intro k hk
  have hf : factor u r a k=factor u r a l := by simp [factor,hk.ne,he]
  rw [before,raw_cons,hf,hk.mass,shifted_block]
  rfl

theorem mark_cell (a : Multiset L) (l : Word L)
    (ha : l≠[] → a≠0) (h : l≠[] → Valid l l.sum) :
    mark i (raw H m r u s q x) (a::l) =
      (factor u r a l • oneSeat H m r (q i) (cell u s q a l.sum) x (paint u s i)) *
        raw H m r u s q x l +
      (factor u r a l • blockValue H m r (cell u s q a l.sum) (pushMode (q i) x)) *
        mark i (raw H m r u s q x) l := by
  rw [mark,mark_before H m r u s q x i a l h,
    raw_cons H m r u s q x {i},←neg_mul,inverse_slot H m r u s q x i _ (by simp),
    raw_cons H m r u s q x (i ::ₘ a),vertex_slot H m r u s q x i a l ha,
    raw_cons H m r u s q x a,seat_sum,List.sum_cons]
  simp only [cell,drift,←mul_assoc,mul_smul_comm,smul_add,add_mul]

theorem word_seats {l : Word L} {b} (h : Valid l b) :
    mark i (raw H m r u s q x) l =
      bill u r l • allSeats H m r (paint u s i) (q i) (layout u s q l) x := by
  induction l generalizing b with
  | nil => simp [layout,mark,allSeats]
  | cons a l ih =>
    have hd : mark i (raw H m r u s q x) l =
        bill u r l • allSeats H m r (paint u s i) (q i) (layout u s q l) x := by
      by_cases hl : l=[]
      · subst l;simp [layout,mark,allSeats]
      exact ih (h.tail.2 hl)
    rw [mark_cell H m r u s q x i a l h.tail.1 h.tail.2,hd,raw,bill,layout,allSeats]
    simp only [smul_mul_assoc,mul_smul_comm,smul_add,←mul_smul,mul_comm (factor u r a l) (bill u r l)]

end UV.BoxLimit.Source

end

/-! The unmarked cycle really is fixed when the distinguished
incident photon is varied. Each occurrence of a nonvanishing word
has the mandatory final spatial hopping, including the order-zero
case. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace
variable {L : Type} (u : Kind L) (s : Aux L) (q : L → V)

theorem cycle_exists {l : Word L} {b} (h : Valid l b) {r : ℝ} (hc : bill u r l≠0) :
    ∃ w : Cycle,layout u s q l=w.pieces := by
  induction h with
  | root a =>
    have ha : spatial u a := by
      by_contra hn
      exact hc (by simp [bill,factor,hn])
    exact ⟨⟨[],drift q a 0,frozen u a (position s q a 0)⟩,by
      simp only [layout,cell,List.sum_nil,if_pos ha,Cycle.pieces,List.nil_append]⟩
  | @insert a l m _ _ ih =>
    rw [bill] at hc
    obtain ⟨w,hw⟩ := ih (right_ne_zero_of_mul hc)
    refine ⟨⟨cell u s q a l.sum :: w.blocks,w.last,w.root⟩,?_⟩
    rw [layout,hw]
    rfl

variable [DecidableEq L] {i : L} (p : V)

theorem fixed_flux {a : Multiset L} (hi : i∉a) :
    flux (Function.update q i p) a=flux q a := by
  exact flux_eq fun j hj => Function.update_of_ne (by rintro rfl;exact hi hj) _ _

theorem fixed_slide {a : Multiset L} (hi : i∉a) :
    slide s (Function.update q i p) a=slide s q a := by
  apply flux_eq
  intro j hj
  rw [Function.update_of_ne (show j≠i by rintro rfl;exact hi hj)]

theorem fixed_layout {l : Word L} (hi : i∉l.sum) :
    layout u s (Function.update q i p) l=layout u s q l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.sum_cons] at hi
    have hb := (not_or.mp (mt Multiset.mem_add.mpr hi))
    rw [layout,layout,ih hb.2]
    simp only [cell,drift,position,fixed_flux q p hi,fixed_flux q p hb.2,fixed_slide s q p hb.1]

omit [DecidableEq L] in
theorem front {l : List L} (h : i∈l) : ∃ k,l.Perm (i::k) := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with e|e
    · subst a;exact ⟨l,.refl _⟩
    obtain ⟨k,hk⟩ := ih e
    exact ⟨a::k,(hk.cons a).trans (.swap i a k)⟩

end UV.BoxLimit.Source

end

/-! All locations of every incident photon are produced by the same
labelled mixed variation of the closed component. The reference
word contains no copy of the distinguished label. No Ward inequality
or all-positions hypothesis enters this result. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
variable (H : RootedHopping ι) (m : ℝ) (u : Kind L)

def kernel (l : Word L) (z : Args L) (x : RootMomentum) : ℂ :=
  (raw H m (lapse z.1) u z.1 z.2 x l).trace

def closed (us : List L) : CTField (Args L) ℂ :=
  collect (kernel H m u) (.mixed us)

def chosen (a : Option (Fin 3)) : Role := match a with
  | none => .temporal
  | some _ => .transverse

def Incident (us : List L) (k : L → Role) :=
  ∀ i,k i≠.free → i∈us ∧ chosen (u i)=k i

def modeAt [DecidableEq L] (s : Aux L) (q : L → V) (i : L) :
    CTField (Args L) ℂ →+ (V → RootMomentum → ℂ) where
  toFun F p x := F (s,Function.update q i p) x
  map_zero' := rfl
  map_add' _ _ := rfl

def traceAt (z : Args L) (x : RootMomentum) : CTField (Args L) ℂ →+ ℂ where
  toFun F := F z x
  map_zero' := rfl
  map_add' _ _ := rfl

def takeTrace : Mat →+ ℂ where
  toFun X := X.trace
  map_zero' := by simp
  map_add' _ _ := by simp

theorem mark_trace {l : Word L} {b} (h : Valid l b) (i : L) (z : Args L) (x : RootMomentum) :
    mark i (kernel H m u) l z x =
      (mark i (raw H m (lapse z.1) u z.1 z.2 x) l).trace := by
  let F := fun k => kernel H m u k z x
  have h1 := mark_map h i (traceAt z x) (kernel H m u) F (fun _ _ => rfl)
  have h2 := mark_map h i takeTrace (raw H m (lapse z.1) u z.1 z.2 x) F (fun _ _ => rfl)
  exact h1.trans h2.symm

variable [DecidableEq L] (s : Aux L) (q : L → V)

theorem atom_placements {l : Word L} {b} (h : Valid l b) {i : L} (hi : i∉b)
    {k : Role} (hk : chosen (u i)=k) :
    Placements H m (lapse s) k (modeAt s q i (mark i (kernel H m u) l)) := by
  have he : modeAt s q i (mark i (kernel H m u) l) =
      fun p x => bill u (lapse s) l * (allSeats H m (lapse s) (paint u s i) p
        (layout u s q l) x).trace := by
    funext p x
    change mark i (kernel H m u) l (s,Function.update q i p) x=_
    rw [mark_trace H m u h,word_seats H m _ u _ _ x i h,Matrix.trace_smul,smul_eq_mul]
    dsimp only
    rw [Function.update_self,fixed_layout u s q p (show i∉l.sum from h.mass.symm ▸ hi)]
  rw [he]
  by_cases hz : bill u (lapse s) l=0
  · simp only [hz,zero_mul];exact .zero
  obtain ⟨w,hw⟩ := cycle_exists u s q h hz
  rw [hw]
  have hr : (paint u s i).role=k := by
    rw [←hk]
    cases hi' : u i <;> simp [paint,hi',Mark.role,chosen]
  exact .scale (fun _ => bill u (lapse s) l) (.atom w _ hr)

theorem assembled {us : List L} {k : L → Role} (hn : us.Nodup) (h : Incident u us k) :
    Assembled H m lapse k (closed H m u us) := by
  intro i hi s q
  obtain ⟨hu,hk⟩ := h i hi
  obtain ⟨w,hw⟩ := front hu
  have ho : i∉(w:Multiset L) := (List.nodup_cons.mp (hw.nodup_iff.mp hn)).1
  change Placements H m (lapse s) (k i) (modeAt s q i (collect (kernel H m u) (.mixed us)))
  rw [collect_mixed hw,CTVariation.mixed,collect_diff]
  let P := fun f => Placements H m (lapse s) (k i) (modeAt s q i f)
  refine (uses_mixed w).lift P (fun hp hq => Placements.add hp hq) ?_ (mark i (kernel H m u)) ?_
  · intro f hf
    have hz := Placements.scale (fun _ => (-1:ℂ)) hf
    dsimp only [P]
    rw [map_neg]
    simp only [neg_one_mul] at hz
    exact hz
  intro l hl
  exact atom_placements H m u s q hl ho hk

end UV.BoxLimit.Source

end

/-! Convert the completely evaluated blocks to the affine closed-word
calculus. The carrier shifts, the chord fractions and the location
of the final marked hopping are all constructed from the word. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

variable [Fintype L] [DecidableEq L] (u : Kind L)
  (H : RootedHopping ι) (m r : ℝ)

def wire (a b : Multiset L) : RootWilsonRoute (Args L) :=
  (linkPath b a).hop (dirs u a.toList)

open Classical in
def slot (a b : Multiset L) : RootWordSlot (Args L) :=
  ⟨(carrierPath (a+b)).carrier,if spatial u a then some (wire u a b) else none⟩

theorem wire_value (a b : Multiset L) (s : Aux L) (q : L → V) (x : Spatial) :
    (wire u a b).value H.symbol (s,q) x =
      (frozen u a (position s q a b)).value H.symbol () x := by
  rw [wire,frozen_hop,link_vec,frozen_value,symbol_eq]
  rfl

theorem carrier_value (a b : Multiset L) (s : Aux L) (q : L → V) (x : RootMomentum) :
    (carrierPath (a+b)).carrier.value H m r (s,q) x =
      H.inverse m r (x+drift q a b) := by
  change H.inverse m r (x+orderedPhotonChart ((carrierPath (a+b)).vec (s,q)))=_
  rw [carrier_vec]
  rfl

theorem slot_value (a b : Multiset L) (s : Aux L) (q : L → V) (x : RootMomentum) :
    (slot u a b).value H m r (s,q) x=blockValue H m r (cell u s q a b) x := by
  classical
  by_cases ha : spatial u a
  · simp only [slot,RootWordSlot.value,RootWordSlot.vertex,cell,ha,if_true,blockValue,
      Block.vtx,wire_value,carrier_value]
  simp only [slot,RootWordSlot.value,RootWordSlot.vertex,cell,if_neg ha,blockValue,
    Block.vtx,carrier_value]

theorem slot_ok (a b : Multiset L) : SlotAffine step (slot u a b) := by
  refine ⟨carrier_affine _,?_⟩
  intro w hw
  by_cases ha : spatial u a
  · simp only [slot,if_pos ha,Option.some.injEq] at hw
    subst w
    exact hop_affine _ _
  simp [slot,ha] at hw

def RoutedChain (w : CTChain (Args L)) :=
  HopAffine step w.root ∧ CarrierAffine step w.last ∧ ∀ j∈w.slots,SlotAffine step j

omit [Fintype L] in
theorem close_ok {w : CTChain (Args L)} (h : RoutedChain w) : LoopAffine step w.close := by
  rcases w with ⟨l,c,t⟩
  obtain ⟨ht,hc,hl⟩ := h
  have hu : SlotAffine step (⟨c,none⟩ : RootWordSlot (Args L)) :=
    ⟨hc,by simp⟩
  change ∀ j∈l,SlotAffine step j at hl
  rcases l with _|⟨j,_|⟨k,l⟩⟩
  · exact ⟨ht,hc⟩
  · exact ⟨ht,hl j (by simp),hu,by simp⟩
  refine ⟨ht,hl j (by simp),hl k (by simp),?_⟩
  intro v hv
  rcases List.mem_append.mp hv with h|h
  · exact hl v (by simp [h])
  rw [List.mem_singleton.mp h]
  exact hu

theorem route_closed {l : Word L} {b} (h : Valid l b) {r₀ : ℝ} (hb : bill u r₀ l≠0) :
    ∃ w : CTChain (Args L),RoutedChain w ∧
      ∀ s q x,CTChain.value H m (lapse ∘ Prod.fst) w (s,q) x =
        concatenate H m (lapse s) (layout u s q l) x := by
  induction h with
  | root a =>
    have ha : spatial u a := by
      by_contra hn
      exact hb (by simp [bill,factor,hn])
    refine ⟨⟨[],(carrierPath (a+0)).carrier,wire u a 0⟩,
      ⟨hop_affine _ _,carrier_affine _,by simp⟩,?_⟩
    intro s q x
    simp only [layout,concatenate,List.sum_nil,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,CTChain.value,rootWordTail,Function.comp_apply,one_mul,
      carrier_value,wire_value,blockValue,cell,if_pos ha,Block.vtx]
  | @insert a l b _ hl ih =>
    rw [bill] at hb
    obtain ⟨w,⟨hr,hw,hj⟩,he⟩ := ih (right_ne_zero_of_mul hb)
    refine ⟨⟨slot u a b::w.slots,w.last,w.root⟩,⟨hr,hw,?_⟩,?_⟩
    · intro j h
      rcases List.mem_cons.mp h with rfl|h
      · exact slot_ok _ _ _
      exact hj _ h
    intro s q x
    have he' := he s q x
    simp only [CTChain.value,rootWordTail,Function.comp_apply] at he'
    simp only [CTChain.value,rootWordTail,Function.comp_apply,List.map_cons,List.prod_cons,
      mul_assoc,he',slot_value]
    rw [layout,hl.mass]
    rfl

end UV.BoxLimit.Source

end

/-! Every coefficient of the labelled closed source is an expression
in the graph calculus, with its own bounded measurable interpolation
weight. Both affine routing and the required insertion identities
are conclusions. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
  (u : Kind L) (H : RootedHopping ι) (m : ℝ)

theorem factor_meas (a : Multiset L) (l : Word L) :
    Measurable (fun s : Aux L => factor u (lapse s) a l) := by
  unfold factor
  split_ifs <;> first | exact measurable_const | exact Complex.measurable_ofReal.comp lapse_meas

theorem factor_norm (a : Multiset L) (l : Word L) (s : Aux L) :
    ‖factor u (lapse s) a l‖ ≤ 1 := by
  have h : ‖(lapse s:ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact lapse_abs s
  unfold factor
  split_ifs <;> first | exact h | simp

theorem bill_meas (l : Word L) : Measurable (fun s : Aux L => bill u (lapse s) l) := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih => exact (factor_meas u a l).mul ih

theorem bill_norm (l : Word L) (s : Aux L) : ‖bill u (lapse s) l‖≤1 := by
  induction l with
  | nil => simp [bill]
  | cons a l ih =>
    rw [bill,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (factor_norm u a l s)).trans ih

variable [DecidableEq L] [Fintype L]

theorem expression_atom {l : Word L} {b} (h : Valid l b) :
    Expression H m lapse (kernel H m u l) := by
  by_cases hz : ∃ r,bill u r l≠0
  · obtain ⟨r,hr⟩ := hz
    obtain ⟨w,hw,he⟩ := route_closed u H m h hr
    have hh : kernel H m u l=fun z x => bill u (lapse z.1) l •
        ctLoop H m (lapse ∘ Prod.fst) w.close z x := by
      funext z x
      rcases z with ⟨s,q⟩
      rw [kernel,raw,Matrix.trace_smul,←he,CTChain.trace]
      rfl
    rw [hh]
    exact .weight _ (bill_meas u l) ⟨1,bill_norm u l⟩ (.word _ (close_ok hw))
  push Not at hz
  have hh : kernel H m u l=fun _ _ => 0 := by
    funext z x
    simp [kernel,raw,hz]
  rw [hh]
  exact .zero

omit [Fintype L] in
theorem expression_neg {F : CTField (Args L) ℂ} (h : Expression H m lapse F) :
    Expression H m lapse (-F) := by
  have he : -F=fun z x => (-1:ℂ) • F z x := by
    funext z x
    simp
  rw [he]
  exact .weight _ measurable_const ⟨1,fun _ => by simp⟩ h

theorem expression (us : List L) : Expression H m lapse (closed H m u us) :=
  (uses_mixed us).lift (Expression H m lapse)
    (fun h g => Expression.add h g) (fun h => expression_neg _ _ h)
    (kernel H m u) (fun _ h => expression_atom u H m h)

variable [Nonempty ι]

theorem source_vertex (hm : 0<m) (μ : Measure (Aux L)) [IsProbabilityMeasure μ]
    {us : List L} {k : L → Role} (hn : us.Nodup) (h : Incident u us k) :
    Vertex H m k (imageSum μ (closed H m u us)) (total μ (closed H m u us)) :=
  actual_vertex hm μ lapse_meas lapse_abs (expression u H m us) (assembled H m u hn h)

end UV.BoxLimit.Source

end

/-! The same product of uniform chord fractions serves every term
in the differentiated sum. Restriction to distinct labels preserves
the product law, and disjoint sets of marks integrate independently
without permuting the matrix factors. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open ProbabilityTheory

def segment : Measure ℝ := volume.restrict (Icc 0 1)

instance segment_prob : IsProbabilityMeasure segment := ⟨by simp [segment,Real.volume_Icc]⟩

def cube (L : Type) [Fintype L] : Measure (L → ℝ) := Measure.pi (fun _ => segment)

instance cube_prob (L : Type) [Fintype L] : IsProbabilityMeasure (cube L) := by
  unfold cube
  infer_instance

variable {L K : Type} [Fintype L] [Fintype K]

theorem cube_eval (i : L) : MeasurePreserving (Function.eval i) (cube L) segment :=
  measurePreserving_eval (fun _ => segment) i

theorem cube_ae : ∀ᵐ t ∂cube L,∀ i,t i∈Icc (0:ℝ) 1 := by
  apply ae_all_iff.mpr
  intro i
  have h : ∀ᵐ x ∂segment,x∈Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  exact (cube_eval i).quasiMeasurePreserving.ae h

theorem cube_coordinates {j : K → L} (hj : Function.Injective j) :
    MeasurePreserving (fun t : L → ℝ => fun i => t (j i)) (cube L) (cube K) := by
  have hi : iIndepFun (fun i (t : L → ℝ) => t i) (cube L) :=
    iIndepFun_pi (μ:=fun _ : L => segment) (X:=fun _ => id)
      (fun _ => aemeasurable_id)
  have hd : iIndepFun (fun i (t : L → ℝ) => t (j i)) (cube L) := hi.precomp hj
  refine ⟨measurable_pi_lambda _ (fun i => measurable_pi_apply _),?_⟩
  have h := (iIndepFun_iff_map_fun_eq_pi_map (f:=fun i (t : L → ℝ) => t (j i))
    (fun i => (measurable_pi_apply _).aemeasurable)).mp hd
  exact h.trans (congrArg Measure.pi (funext fun i => (cube_eval (j i)).map_eq))

def splice (g : L → Prop) [DecidablePred g] (z : (L → ℝ) × (L → ℝ)) (i : L) :=
  if g i then z.1 i else z.2 i

theorem cube_splice (g : L → Prop) [DecidablePred g] :
    MeasurePreserving (splice g) ((cube L).prod (cube L)) (cube L) := by
  let j : L → L ⊕ L := fun i => if g i then .inl i else .inr i
  have hj : Function.Injective j := by
    intro a b h
    simpa [j,apply_ite (Sum.elim id id)] using congrArg (Sum.elim id id) h
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : L ⊕ L => ℝ)
  have he : MeasurePreserving e (cube (L ⊕ L)) ((cube L).prod (cube L)) :=
    measurePreserving_sumPiEquivProdPi (fun _ => segment)
  have hp := (cube_coordinates hj).comp he.symm
  have hx : splice g=(fun t : L ⊕ L → ℝ => fun i => t (j i)) ∘ e.symm := by
    funext z i
    by_cases h : g i
    · simp only [Function.comp_apply,j,splice,if_pos h];rfl
    simp only [Function.comp_apply,j,splice,if_neg h];rfl
  rw [hx]
  exact hp

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

omit [Fintype K] [NormedSpace ℝ A] in
theorem cube_integrable {F : (L → ℝ) → A} (h : Continuous F) :
    Integrable F (cube L) := by
  have hc : IsCompact (Set.pi univ (fun _ : L => Icc (0:ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨B,hB⟩ := hc.bddAbove_image h.norm.continuousOn
  exact (integrable_const B).mono' h.aestronglyMeasurable
    (cube_ae.mono fun t ht => hB (mem_image_of_mem _ (show t∈Set.pi univ (fun _ : L => Icc (0:ℝ) 1) from fun i _ => ht i)))

theorem cube_restrict {F : (K → ℝ) → A} (h : Continuous F)
    {j : K → L} (hj : Function.Injective j) :
    (∫ t,F (fun i => t (j i)) ∂cube L)=∫ t,F t ∂cube K := by
  have hp := cube_coordinates hj
  rw [←hp.map_eq,integral_map hp.measurable.aemeasurable h.aestronglyMeasurable]

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

theorem split_contacts (g : L → Prop) [DecidablePred g]
    {F G : (L → ℝ) → R} (hf : Continuous F) (hg : Continuous G)
    (hF : ∀ t v,(∀ i,g i → t i=v i) → F t=F v)
    (hG : ∀ t v,(∀ i,¬g i → t i=v i) → G t=G v) :
    (∫ t,F t*G t ∂cube L)=(∫ t,F t ∂cube L)*(∫ t,G t ∂cube L) := by
  have hp := cube_splice g
  have he : (∫ t,F t*G t ∂cube L)=
      ∫ z,F z.1*G z.2 ∂(cube L).prod (cube L) := by
    calc
      _ = ∫ z,F (splice g z)*G (splice g z) ∂(cube L).prod (cube L) := by
        conv_lhs => rw [←hp.map_eq]
        rw [integral_map hp.measurable.aemeasurable
          (hf.mul hg).aestronglyMeasurable]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with z
        rw [hF (splice g z) z.1 (fun i hi => if_pos hi),hG (splice g z) z.2 (fun i hi => if_neg hi)]
  rw [he,integral_prod _ ((cube_integrable hf).mul_prod (cube_integrable hg))]
  simp_rw [integral_const_mul_of_integrable (cube_integrable hg)]
  exact integral_mul_const_of_integrable (cube_integrable hf)

end UV.BoxLimit.Source

end

/-! Every contact reads the marginal on its own set of distinct
photon labels. Its marginal integral is the original Wilson mark,
with the fraction of each photon kept inside the Fourier symbol. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator SchwartzMap
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
attribute [local instance] rootedSlotMeasurable rootedSlotBorel

def coord (a : Multiset L) := a.toList.get

theorem coord_mem (a : Multiset L) (j : Fin a.toList.length) : coord a j∈a :=
  Multiset.mem_toList.mp (List.get_mem _ _)

theorem coord_injective {a : Multiset L} (ha : a.Nodup) : Function.Injective (coord a) := by
  apply List.nodup_iff_injective_get.mp
  exact Multiset.coe_nodup.mp (by rw [Multiset.coe_toList];exact ha)

theorem by_coord (q : L → V) (a : Multiset L) :
    flux q a=∑ i,q (coord a i) := by
  have he : (a.toList.map q).sum=∑ i,q (coord a i) := by
    rw [←Fin.sum_ofFn]
    have hh := List.map_ofFn (f:=a.toList.get) q
    rw [List.ofFn_get] at hh
    rw [hh]
    rfl
  rw [←he,←Multiset.sum_coe,←Multiset.map_coe,Multiset.coe_toList]
  rfl

variable (q : L → V) (r : Time)

theorem point_position (a b : Multiset L) (t : L → ℝ) :
    position (r,t) q a b =
      point (flux q b)+∑ i,fraction (t (coord a i)) • point (q (coord a i)) := by
  rw [position,slide,by_coord (fun i => fraction (t i) • q i) a]
  change spaceProjection _=spaceProjection _+∑ i,_ • spaceProjection (q (coord a i))
  rw [map_add,map_sum]
  simp only [map_smul]

theorem position_cont (a b : Multiset L) :
    Continuous (fun t => position (r,t) q a b) := by
  simp_rw [point_position]
  unfold fraction
  fun_prop

theorem position_congr {a : Multiset L} (b : Multiset L) {t v : L → ℝ}
    (he : ∀ i∈a,t i=v i) : position (r,t) q a b=position (r,v) q a b := by
  rw [point_position,point_position]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [he _ (coord_mem a i)]

variable [Fintype L] (u : Kind L) (f : 𝓢(Spatial,Matrix ι ι ℂ))

theorem single_average {a : Multiset L} (ha : a.Nodup) (b : Multiset L) (y : Spatial) :
    (∫ t,(frozen u a (position (r,t) q a b)).value f () y ∂cube L) =
      gradedWilsonMark f (dirs u a.toList) (point (flux q b))
        (fun j => point (q (coord a j))) y := by
  let g := fun t : Fin a.toList.length → ℝ =>
    jet f (dirs u a.toList) (y+(point (flux q b)+∑ j,t j • point (q (coord a j))))
  have hc : Continuous g := (jet_cont f _).comp (by fun_prop :
    Continuous (fun t : Fin a.toList.length → ℝ =>
      y+(point (flux q b)+∑ j,t j • point (q (coord a j)))))
  change _=∫ t,g t ∂cube (Fin a.toList.length)
  rw [←cube_restrict hc (coord_injective ha)]
  apply integral_congr_ae
  filter_upwards [cube_ae] with t ht
  have he (i : L) : fraction (t i)=t i := by
    rw [fraction,max_eq_right (ht i).1,min_eq_right (ht i).2]
  simp only [frozen_value,symbol_eq,point_position,he,g]

end UV.BoxLimit.Source

end

/-! Simultaneous contact average. A single fraction cube is used
for the entire matrix word. The forward order of all factors,
including identity vertices and the hopping root, is preserved. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
attribute [local instance] rootedSlotMeasurable rootedSlotBorel

variable (H : RootedHopping ι) (m : ℝ) (u : Kind L) (r : Time)
  (q : L → V) (x : RootMomentum)

open Classical in
def link (a b : Multiset L) : Mat :=
  if spatial u a then gradedWilsonMark H.symbol (dirs u a.toList)
    (point (flux q b)) (fun j => point (q (coord a j))) x.2
  else 1

def atCell (a b : Multiset L) (t : L → ℝ) :=
  blockValue H m r.val (cell u (r,t) q a b) x

def atWord (l : Word L) (t : L → ℝ) :=
  concatenate H m r.val (layout u (r,t) q l) x

def integrated : Word L → Mat
  | [] => 1
  | a::l => H.inverse m r.val (x+drift q a l.sum) * link H u q x a l.sum * integrated l

theorem atCell_cont (a b : Multiset L) : Continuous (atCell H m u r q x a b) := by
  unfold atCell
  by_cases ha : spatial u a
  · simp only [blockValue,cell,if_pos ha,Block.vtx,frozen_value,symbol_eq]
    exact continuous_const.mul ((jet_cont _ _).comp (continuous_const.add
      (position_cont q r a b)))
  simp only [blockValue,cell,if_neg ha,Block.vtx]
  exact continuous_const

theorem atCell_congr {a : Multiset L} (b : Multiset L) {t v : L → ℝ}
    (he : ∀ i∈a,t i=v i) : atCell H m u r q x a b t=atCell H m u r q x a b v := by
  simp only [atCell,cell,position_congr q r b he]

theorem atWord_cons (a : Multiset L) (l : Word L) (t : L → ℝ) :
    atWord H m u r q x (a::l) t=atCell H m u r q x a l.sum t * atWord H m u r q x l t := rfl

theorem atWord_cont (l : Word L) : Continuous (atWord H m u r q x l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact (atCell_cont H m u r q x a l.sum).mul ih

theorem atWord_congr {l : Word L} {t v : L → ℝ}
    (h : ∀ i∈l.sum,t i=v i) : atWord H m u r q x l t=atWord H m u r q x l v := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.sum_cons] at h
    rw [atWord_cons,atWord_cons,atCell_congr H m u r q x l.sum
      (fun i hi => h i (Multiset.mem_add.mpr (.inl hi))),
      ih (fun i hi => h i (Multiset.mem_add.mpr (.inr hi)))]

variable [Fintype L]

theorem atCell_average {a : Multiset L} (ha : a.Nodup) (b : Multiset L) :
    (∫ t,atCell H m u r q x a b t ∂cube L) =
      H.inverse m r.val (x+drift q a b) * link H u q x a b := by
  by_cases h : spatial u a
  · simp only [atCell,blockValue,cell,if_pos h,Block.vtx,link]
    have hc : Continuous (fun t => (frozen u a (position (r,t) q a b)).value H.symbol () x.2) := by
      simp only [frozen_value,symbol_eq]
      exact (jet_cont _ _).comp (continuous_const.add (position_cont q r a b))
    rw [integral_const_mul_of_integrable (cube_integrable hc),single_average q r u H.symbol ha]
  simp [atCell,blockValue,cell,h,Block.vtx,link]

theorem word_average {l : Word L} (hn : l.sum.Nodup) :
    (∫ t,atWord H m u r q x l t ∂cube L)=integrated H m u r q x l := by
  classical
  induction l with
  | nil => simp [atWord,layout,concatenate,integrated]
  | cons a l ih =>
    rw [List.sum_cons,Multiset.nodup_add] at hn
    obtain ⟨ha,hb,hd⟩ := hn
    simp only [atWord_cons]
    have he := split_contacts (fun i => i∈a) (atCell_cont H m u r q x a l.sum)
      (atWord_cont H m u r q x l) (fun _ _ hh => atCell_congr H m u r q x _ hh)
      (fun _ _ hh => atWord_congr H m u r q x
        (fun i hi => hh i (Multiset.disjoint_left.mp hd.symm hi)))
    rw [he,atCell_average H m u r q x ha,ih hb,integrated]

theorem raw_average {l : Word L} (hn : l.sum.Nodup) :
    (∫ t,raw H m r.val u (r,t) q x l ∂cube L)=
      bill u r.val l • integrated H m u r q x l := by
  change (∫ t,bill u r.val l • atWord H m u r q x l t ∂cube L)=_
  rw [integral_smul,word_average H m u r q x hn]

end UV.BoxLimit.Source

end

/-! For the periodized source each spatial contact has an independent
lift. A time contact has just the zero lift. The joint sum is
absolutely convergent at fixed charged momentum, before any
interpolation or charged trace. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open UV.CommonSink
open scoped Matrix.Norms.L2Operator
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
attribute [local instance] rootedSlotMeasurable rootedSlotBorel
variable (H : RootedHopping ι) (m : ℝ) (u : Kind L) (r : Time)
  (q : L → V) (x : RootMomentum) {d : ℝ}

open Classical in
def lifted (d : ℝ) (a b : Multiset L) (j : Mode) : Mat :=
  if spatial u a then ∫ y : Spatial,
      (twoBandDisplacementWave (x.2+point (flux q b)) y *
        twoBandLinkVariations (List.ofFn (fun k =>
          twoBandLineMode (dirs u a.toList k) (point (q (coord a k)))
            (y+node (period d) j))) 0) •
        gradedDisplacementKernel H.symbol (y+node (period d) j) ∂tileMass (period d)
  else if j=0 then 1 else 0

def Lifts : Word L → Type
  | [] => Unit
  | _::l => Mode × Lifts l

def windingTerm (d : ℝ) : (l : Word L) → Lifts l → Mat
  | [],_ => 1
  | a::l,j => H.inverse m r.val (x+drift q a l.sum) *
      lifted H u q x d a l.sum j.1 * windingTerm d l j.2

theorem total_grid (hq : ∀ i,Grid d (point (q i))) (b : Multiset L) :
    Grid d (point (flux q b)) := by
  induction b using Multiset.induction_on with
  | empty =>
    rw [show flux q 0=0 by simp [flux],show point 0=0 from map_zero spaceProjection]
    exact grid_zero _
  | @cons i b ih =>
    rw [flux_cons,show point (q i+flux q b)=point (q i)+point (flux q b) from
      map_add spaceProjection _ _]
    exact (hq i).add ih

variable (hd : 0<d) (hq : ∀ i,Grid d (point (q i))) (hx : Grid d x.2)
include hd hq hx

theorem lifted_sum (a b : Multiset L) :
    HasSum (lifted H u q x d a b) (link H u q x a b) := by
  classical
  unfold lifted
  by_cases ha : spatial u a
  · simp only [link,if_pos ha]
    exact periodized_contact hd H.symbol (dirs u a.toList) (point (flux q b))
      (fun i => point (q (coord a i))) (hx.add (total_grid q hq b))
  simp only [link,if_neg ha]
  exact hasSum_ite_eq (0:Mode) (1:Mat)

theorem word_images (l : Word L) :
    HasSum (windingTerm H m u r q x d l) (integrated H m u r q x l) := by
  induction l with
  | nil =>
    change HasSum (fun _ : Unit => (1:Mat)) 1
    simp
  | cons a l ih =>
    let F := fun j => H.inverse m r.val (x+drift q a l.sum) * lifted H u q x d a l.sum j
    let G := windingTerm H m u r q x d l
    have hf : HasSum F (H.inverse m r.val (x+drift q a l.sum)*link H u q x a l.sum) :=
      (lifted_sum H u q x hd hq hx a l.sum).mul_left _
    have hs : Summable (fun i => ‖F i‖) := summable_norm_iff.mpr hf.summable
    have ht : Summable (fun i => ‖G i‖) := summable_norm_iff.mpr ih.summable
    rw [integrated,←hf.tsum_eq,←ih.tsum_eq,tsum_mul_tsum_of_summable_norm hs ht]
    exact (summable_mul_of_summable_norm hs ht).hasSum

variable [Fintype L]

theorem simultaneous_contacts {l : Word L} (hn : l.sum.Nodup) :
    Summable (fun j => ‖bill u r.val l • windingTerm H m u r q x d l j‖) ∧
    HasSum (fun j => bill u r.val l • windingTerm H m u r q x d l j)
      (∫ t,raw H m r.val u (r,t) q x l ∂cube L) := by
  have h := (word_images H m u r q x hd hq hx l).const_smul (bill u r.val l)
  rw [raw_average H m u r q x hn]
  exact ⟨summable_norm_iff.mpr h.summable,h⟩

end UV.BoxLimit.Source

end

/-! The single joint cube averages the entire labelled derivative.
Distributing this integral over the Jacobi expansion is justified
at each charged momentum, also on the grid. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι] [Fintype L]
local notation "Mat" => Matrix ι ι ℂ
attribute [local instance] rootedSlotMeasurable rootedSlotBorel

theorem Uses.average {p : CTVariation L} {b} (h : Uses p b)
    (F : Word L → (L → ℝ) → ℂ) (G : Word L → ℂ)
    (hw : ∀ l,Valid l b → Continuous (F l) ∧ (∫ t,F l t ∂cube L)=G l) :
    Continuous (collect F p) ∧ (∫ t,collect F p t ∂cube L)=collect G p := by
  induction h generalizing F G with
  | root vs => exact hw _ (.root _)
  | insert v vs _ ih =>
    apply ih (before (↑(v::vs)) F) (before (↑(v::vs)) G)
    intro l h
    exact hw _ (.insert (by simp) h)
  | add _ _ h k =>
    obtain ⟨hc,he⟩ := h F G hw
    obtain ⟨kc,ke⟩ := k F G hw
    refine ⟨hc.add kc,?_⟩
    simp only [collect,Pi.add_apply,integral_add (cube_integrable hc) (cube_integrable kc),he,ke]
  | neg _ h =>
    obtain ⟨hc,he⟩ := h F G hw
    refine ⟨hc.neg,?_⟩
    simp only [collect,Pi.neg_apply,integral_neg,he]

variable (H : RootedHopping ι) (m : ℝ) (u : Kind L) (r : Time)
  (q : L → V) (x : RootMomentum)

def coefficient (l : Word L) : Mat := bill u r.val l • integrated H m u r q x l

def sampleAt : CTField (Args L) ℂ →+ ((L → ℝ) → ℂ) where
  toFun F t := F ((r,t),q) x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem closed_average {us : List L} (hn : us.Nodup) :
    (∫ t,closed H m u us ((r,t),q) x ∂cube L) =
      (collect (coefficient H m u r q x) (.mixed us)).trace := by
  let F := fun l t => (raw H m r.val u (r,t) q x l).trace
  let G := fun l => (coefficient H m u r q x l).trace
  let tr := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap
  have h := uses_mixed us
  have he := h.map (sampleAt r q x) (kernel H m u) F (fun _ _ => rfl)
  have ht := h.map takeTrace (coefficient H m u r q x) G (fun _ _ => rfl)
  change (∫ t,sampleAt r q x (collect (kernel H m u) (.mixed us)) t ∂cube L)=
    takeTrace (collect (coefficient H m u r q x) (.mixed us))
  rw [he,ht]
  refine (h.average F G ?_).2
  intro l hl
  have hc : Continuous (fun t => raw H m r.val u (r,t) q x l) :=
    continuous_const.smul (atWord_cont H m u r q x l)
  refine ⟨tr.continuous.comp hc,?_⟩
  change (∫ t,tr (raw H m r.val u (r,t) q x l) ∂cube L)=tr (coefficient H m u r q x l)
  rw [tr.integral_comp_comm (cube_integrable hc),raw_average H m u r q x
    (show l.sum.Nodup by rw [hl.mass];exact hn),coefficient]

open UV.CommonSink in
theorem closed_images {d : ℝ} (hd : 0<d) (hq : ∀ i,Grid d (point (q i)))
    (hx : Grid d x.2) {us : List L} (hn : us.Nodup) :
    (∫ t,closed H m u us ((r,t),q) x ∂cube L) =
      (collect (fun l => bill u r.val l • (∑' j,windingTerm H m u r q x d l j))
        (.mixed us)).trace := by
  rw [closed_average H m u r q x hn]
  simp only [(word_images H m u r q x hd hq hx _).tsum_eq]
  rfl

end UV.BoxLimit.Source

end

/-! Labelled multilinear source coefficients. Extracting any mixed
jet at zero selects exactly its own contact, even if two independent
labels carry identical Fourier transfers. No factorial is missing. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped ContDiff
variable {L : Type} [Fintype L] [DecidableEq L]

def pulse (i : L) : L → ℝ := Pi.single i 1

def mon (A : Finset L) (y : L → ℝ) : ℂ := ↑(∏ i ∈ A,y i)

omit [DecidableEq L] in
theorem mon_smooth (A : Finset L) : ContDiff ℝ ∞ (mon A) := by
  classical
  have hc : ContDiff ℝ ∞ (fun y : L → ℝ => ∏ i ∈ A,y i) := by
    induction A using Finset.induction with
    | empty => simp only [Finset.prod_empty];exact contDiff_const
    | insert i A hi ih =>
      simp only [Finset.prod_insert hi]
      exact (contDiff_apply ℝ ℝ i).mul ih
  exact Complex.ofRealCLM.contDiff.comp hc

omit [Fintype L] [DecidableEq L] in
theorem mon_zero {A : Finset L} (ha : A≠∅) : mon A 0=0 := by
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr ha
  have h : (∏ j ∈ A,(0:L → ℝ) j)=0 := Finset.prod_eq_zero hi rfl
  rw [mon,h,Complex.ofReal_zero]

omit [Fintype L] in
theorem fixed_monomial {A : Finset L} {i : L} (hi : i∉A) (y : L → ℝ) (t : ℝ) :
    mon A (y+t • pulse i)=mon A y := by
  unfold mon
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have h : j≠i := fun h => hi (h ▸ hj)
  simp [pulse,h]

theorem mon_line (i : L) (A : Finset L) :
    ctJet [pulse i] (mon A) = if i∈A then mon (A.erase i) else fun _ => 0 := by
  funext y
  by_cases hi : i∈A
  · rw [if_pos hi]
    have hm (z : L → ℝ) : mon A z = (z i:ℂ)*mon (A.erase i) z := by
      rw [mon,mon,← Finset.mul_prod_erase _ _ hi,Complex.ofReal_mul]
    have h (t : ℝ) : mon A (y+t • pulse i)=((y i+t:ℝ):ℂ)*mon (A.erase i) y := by
      rw [hm,fixed_monomial (Finset.notMem_erase _ _)]
      simp [pulse]
    change deriv (fun t : ℝ => mon A (y+t • pulse i)) 0=_
    simp only [h]
    simpa using (((hasDerivAt_id' (0:ℝ)).const_add (y i)).ofReal_comp.mul_const
      (mon (A.erase i) y)).deriv
  rw [if_neg hi]
  simp only [ctJet,fixed_monomial hi,deriv_const']

theorem mon_jet (l : List L) (A : Finset L) :
    ctJet (l.map pulse) (mon A) 0 = if (l:Multiset L)=A.val then 1 else 0 := by
  induction l generalizing A with
  | nil =>
    by_cases h : A=∅
    · simp [h,ctJet,mon]
    have hv : (0:Multiset L)≠A.val := fun he => h (Finset.val_inj.mp he.symm)
    simp [ctJet,mon_zero h,hv]
  | cons i l ih =>
    have hp : (pulse i :: l.map pulse).Perm (l.map pulse ++ [pulse i]) := by
      simpa using (List.perm_append_comm (l₁:=[pulse i]) (l₂:=l.map pulse))
    rw [List.map_cons,jet_perm (mon_smooth A) hp,ctJet_append,mon_line]
    by_cases hi : i∈A
    · have hh : i ::ₘ (A.erase i).val=A.val := by
        rw [←Finset.insert_val_of_notMem (Finset.notMem_erase i A),Finset.insert_erase hi]
      rw [if_pos hi,ih,←hh,←Multiset.cons_coe]
      simp only [Multiset.cons_inj_right]
    have he : (↑(i::l):Multiset L)≠A.val :=
      fun h => hi (show i∈A.val by rw [←h];simp)
    rw [if_neg hi,if_neg he]
    cases l.map pulse with
    | nil => rfl
    | cons => exact ctJet_const _ _ _ _

end UV.BoxLimit.Source

end

/-! All derivative orders of a given labelled source are obtained
from a single smooth pencil. Repeated labels are absent from the
square-free source projection, whereas repeated transfers are allowed. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped ContDiff Matrix.Norms.L2Operator
variable {L ι : Type} [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

def mon₀ (A : Finset L) (y : L → ℝ) := mon A y-mon A 0

omit [DecidableEq L] in
theorem mon₀_smooth (A : Finset L) : ContDiff ℝ ∞ (mon₀ A) :=
  (mon_smooth A).sub contDiff_const

theorem mon₀_jet (i : L) (l : List L) (A : Finset L) :
    ctJet ((i::l).map pulse) (mon₀ A) 0 =
      if (↑(i::l):Multiset L)=A.val then 1 else 0 := by
  rw [←mon_jet]
  have he : mon₀ A=fun y => mon A y+(-mon A 0) := funext fun _ => sub_eq_add_neg _ _
  rw [he,ctJet_add (mon_smooth A) contDiff_const,List.map_cons,ctJet_const,add_zero]

def series (C : Multiset L → Mat) (y : L → ℝ) : Mat :=
  ∑ A : Finset L,mon₀ A y • C A.val

theorem series_jet (C : Multiset L → Mat) {i : L} {l : List L} (hn : (i::l).Nodup) :
    ctJet ((i::l).map pulse) (series C) 0 = C (↑(i::l)) := by
  let B : Finset L := ⟨↑(i::l),hn⟩
  let f := fun (A : Finset L) (y : L → ℝ) => mon₀ A y • C A.val
  have h (A : Finset L) : ContDiff ℝ ∞ (f A) :=
    ((ContinuousLinearMap.toSpanSingleton ℂ (C A.val)).restrictScalars ℝ).contDiff.comp
      (mon₀_smooth A)
  unfold series
  rw [ctJet_sum Finset.univ f h,Finset.sum_eq_single B]
  · dsimp only [f]
    rw [ctJet_amp (mon₀_smooth B),mon₀_jet,if_pos (show (↑(i::l):Multiset L)=B.val from rfl),one_smul]
  · intro A _ he
    dsimp only [f]
    rw [ctJet_amp (mon₀_smooth A),mon₀_jet,if_neg (show (↑(i::l):Multiset L)≠A.val from
      fun hh => he (Finset.val_inj.mp hh.symm)),zero_smul]
  simp

omit [DecidableEq L] in
theorem series_contacts {B : Type} {F : B → CTField Unit (Matrix ι ι ℂ)}
    (C : Multiset L → RootMomentum → Mat)
    (hc : ∀ a,(∀ x,C a x=0) ∨ ∃ b z,∀ x,C a x=(z:ℂ) • F b () x) :
    CTContacts F (fun _ x => series (fun a => C a x)) := by
  apply CTContacts.finite_sum Finset.univ
    (fun (A : Finset L) _ x y => mon₀ A y • C A.val x)
  intro A
  rcases hc A.val with h|⟨b,z,h⟩
  · simp only [h,smul_zero];exact .zero
  have he : (fun (_ : Unit) x y => mon₀ A y • C A.val x)=
      fun (s : Unit) x y => z • (mon₀ A y • F b s x) := by
    funext s x y
    rw [h,smul_comm]
  rw [he]
  exact (CTContacts.mark b _ (mon₀_smooth A) (sub_self _)).scale
    (fun _ => z) measurable_const ‖z‖ (fun _ => le_rfl)

end UV.BoxLimit.Source

end

/-! A concrete Fourier action with a single source variable per label.
All subsets contribute to the same entry when their transfers agree.
The temporal primitive has been factored out, leaving −1 on each
singleton temporal vertex. The spatial part is the straight Wilson
multiplier, with the column momentum as its base. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
open Classical
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
variable (H : RootedHopping ι) (u : Kind L) (q : L → OSFourSpace)

def momentum (a : Multiset L) := orderedPhotonChart (flux q a)
def chord (j : RootMomentum) (a : Multiset L) : RootWilsonRoute Unit :=
  ⟨a.toList.length,dirs u a.toList,fun _ => j.2,fun k _ => point (q (coord a k)),
   measurable_const,fun _ => measurable_const⟩

def incoming (i : RootMomentum) (a : Multiset L) := i-momentum q a

def onContact (i j : RootMomentum) (a : Multiset L) (_ : RootMomentum) : Mat :=
  if incoming q i a=j then
    if spatial u a then 0 else if a.card=1 then (-1:ℂ) • (1:Mat) else 0
  else 0

def hopContact (i j : RootMomentum) (a : Multiset L) (x : RootMomentum) : Mat :=
  if incoming q i a=j then
    if spatial u a then ctRoot H (chord u q j a) () x else 0
  else 0

variable [Fintype L] [DecidableEq L]

def targets (i : RootMomentum) : Finset RootMomentum :=
  Finset.univ.image (fun A : Finset L => incoming q i A.val)

def action : CTAction H Unit (L → ℝ) RootMomentum where
  shift i _ := i
  measurable _ := measurable_const
  V i j _ x := series (fun a => onContact (ι:=ι) u q i j a x)
  W i j _ x := series (fun a => hopContact H u q i j a x)
  temporal := by
    intro i j
    apply series_contacts (onContact (ι:=ι) u q i j)
    intro a
    by_cases hi : incoming q i a=j
    · by_cases ha : spatial u a
      · left;simp [onContact,hi,ha]
      by_cases ht : a.card=1
      · right;exact ⟨(),-1,fun x => by simp [onContact,hi,ha,ht,ctTemporal,ctVertex]⟩
      left;simp [onContact,hi,ha,ht]
    left;simp [onContact,hi]
  spatial := by
    intro i j
    apply series_contacts (hopContact H u q i j)
    intro a
    by_cases hi : incoming q i a=j
    · by_cases ha : spatial u a
      · right;exact ⟨chord u q j a,1,fun x => by simp [hopContact,hi,ha]⟩
      left;simp [hopContact,hi,ha]
    left;simp [hopContact,hi]
  steps := targets q
  support := by
    intro i j hj _ x y
    have hh (A : Finset L) : incoming q i A.val≠j :=
      fun h => hj (Finset.mem_image.mpr ⟨A,Finset.mem_univ _,h⟩)
    simp only [series,onContact,hopContact,hh,if_false,smul_zero,Finset.sum_const_zero,and_self]

end UV.BoxLimit.Source

end

/-! Elementary jets of the interpolated action. The signs of the
primitive and the exact power of the interpolation parameter are
fixed at the operator level. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
open Classical
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
variable (H : RootedHopping ι) (m : ℝ) (u : Kind L) (q : L → V) (x : RootMomentum)

theorem momentum_zero : momentum q 0=0 := by
  have he := chart_sum 0 0
  rw [add_zero] at he
  exact (show momentum q 0=orderedPhotonChart 0 by simp [momentum,flux]).trans
    (add_left_cancel ((add_zero _).trans he)).symm

theorem suffix (a b : Multiset L) :
    incoming q (momentum q (a+b)) a=momentum q b := by
  unfold incoming momentum
  rw [flux_add,chart_sum,add_comm,add_sub_cancel_right]

def valueAt (a : Multiset L) (j : RootMomentum) (x : RootMomentum) : Mat :=
  if spatial u a then ctRoot H (chord u q j a) () x else 1

theorem valueAt_link (a b : Multiset L) :
    valueAt H u q a (momentum q b) x=link H u q x a b := by
  unfold valueAt link
  split_ifs <;> rfl

theorem valueAt_zero : valueAt H u q 0 0 x=H.symbol x.2 := by
  have he {d : ℕ} (hd : d=0) (w : Fin d → UnitVector Spatial) (j : Fin d → Spatial) :
      gradedWilsonMark H.symbol w 0 j x.2=H.symbol x.2 := by
    subst d
    simp [gradedWilsonMark,iteratedFDeriv_zero_apply]
  rw [valueAt,if_pos (by simp [spatial])]
  exact he (show (0:Multiset L).toList.length=0 by rw [Multiset.toList_zero];rfl)
    (dirs u (0:Multiset L).toList) (fun j => point (q (coord 0 j)))

variable [Fintype L] [DecidableEq L]

omit [DecidableEq L] in
theorem reached (i : RootMomentum) {a : Multiset L} (ha : a.Nodup) :
    incoming q i a∈targets q i :=
  Finset.mem_image.mpr ⟨⟨a,ha⟩,Finset.mem_univ _,rfl⟩

theorem operator_step (r : ℝ) (i j : RootMomentum) {k : L} {ks : List L}
    (hn : (k::ks).Nodup) {l : Word L} (hl : l≠[]) :
    ctJet ((k::ks).map pulse) ((action H u q).operator m (fun _ => r) i j () x) 0 =
      if incoming q i (↑(k::ks))=j then factor u r (↑(k::ks)) l •
        valueAt H u q (↑(k::ks)) j x else 0 := by
  let a : Multiset L := ↑(k::ks)
  rw [List.map_cons,CTAction.operator_jet]
  have ht := series_jet (fun b => onContact (ι:=ι) u q i j b x) hn
  have hw := series_jet (fun b => hopContact H u q i j b x) hn
  change ctJet ((k::ks).map pulse) (series (fun b => onContact (ι:=ι) u q i j b x)) 0 +
    (r:ℂ) • ctJet ((k::ks).map pulse) (series (fun b => hopContact H u q i j b x)) 0=_
  rw [ht,hw]
  by_cases hij : incoming q i a=j
  · by_cases ha : spatial u a
    · dsimp only [a] at hij ha
      simp [onContact,hopContact,hij,ha,factor,hl,valueAt]
    dsimp only [a] at hij ha
    simp only [onContact,hopContact,hij,if_true,ha,if_false,smul_zero,add_zero,factor,hl,
      valueAt,ne_eq,not_false_eq_true,true_and]
    split_ifs <;> simp
  dsimp only [a] at hij
  simp only [onContact,hopContact,hij,if_false,smul_zero,add_zero]

theorem root_step (r : ℝ) {ks : List L} (hn : ks.Nodup) :
    ctJet (ks.map pulse) ((action H u q).hop (momentum q ks) 0 () x) 0 =
      factor u r ks [] • link H u q x ks 0 := by
  rw [←valueAt_link,momentum_zero]
  cases ks with
  | nil =>
    rw [List.map_nil,ctJet,CTAction.hop,CTContacts.unmarked ((action H u q).spatial _ _)]
    simp [momentum_zero,valueAt_zero,factor,spatial,action]
  | cons k ks =>
    rw [List.map_cons,CTAction.hop_jet]
    change ctJet ((k::ks).map pulse) (series
      (fun b => hopContact H u q (momentum q (↑(k::ks))) 0 b x)) 0=_
    rw [series_jet _ hn]
    simp only [hopContact,incoming,sub_self,if_true,factor,valueAt]
    split_ifs <;> simp_all

end UV.BoxLimit.Source

end

/-! Exact travel of every marked inverse and contact through the
actual Fourier action. The induction follows the operator product
from the input column. Its index is the sum of the downstream
momenta, including temporal components. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
open Classical
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
variable (H : RootedHopping ι) (m : ℝ) (u : Kind L) (r : Time)
  (q : L → V) (x : RootMomentum)

def lead (a b : Multiset L) : Mat :=
  H.inverse m r.val (x+drift q a b) * (factor u r.val a [0] • link H u q x a b)

theorem step_coeff (a : Multiset L) {l : Word L} {b} (h : Valid l b) :
    lead H m u r q x a b * coefficient H m u r q x l=coefficient H m u r q x (a::l) := by
  have hf : factor u r.val a [0]=factor u r.val a l := by simp [factor,h.ne]
  rw [lead,hf,coefficient,coefficient,bill,integrated,h.mass]
  simp only [smul_mul_assoc,mul_smul_comm,←mul_smul,mul_comm (bill u r.val l) (factor u r.val a l)]

theorem step_collect (a : Multiset L) {p : CTVariation L} {b} (h : Uses p b) :
    lead H m u r q x a b * collect (coefficient H m u r q x) p =
      collect (before a (coefficient H m u r q x)) p :=
  h.map (act (lead H m u r q x a b)) _ _ fun _ hl => step_coeff H m u r q x a hl

variable [Fintype L] [DecidableEq L]

def pencil := (action H u q).source m (r:=fun _ => r.val) measurable_const
  (fun _ => abs_le.mpr r.property)

theorem route_start {ks : List L} (hn : ks.Nodup) :
    (pencil H m u r q).route () x (tag pulse (.root ks)) (momentum q ks) 0 =
      coefficient H m u r q x [ks] := by
  rw [tag,CTShift.route]
  change H.inverse m r.val (x+momentum q ks) *
    ctJet (ks.map pulse) ((action H u q).hop (momentum q ks) 0 () x) 0=_
  rw [root_step H u q x r.val hn]
  simp [coefficient,bill,integrated,drift,momentum]

theorem route_insert {ks : List L} {k : L} (hn : (k::ks).Nodup) (b : Multiset L)
    (p : CTVariation L) :
    (pencil H m u r q).route () x (tag pulse (.insert k ks p))
      (momentum q ((↑(k::ks):Multiset L)+b)) 0 =
      lead H m u r q x (↑(k::ks)) b *
        (pencil H m u r q).route () x (tag pulse p) (momentum q b) 0 := by
  let a : Multiset L := ↑(k::ks)
  let i := momentum q (a+b)
  have hs : incoming q i a=momentum q b := suffix q a b
  have hj (j : RootMomentum) : ctJet (pulse k::ks.map pulse)
      ((pencil H m u r q).D i j () x) 0 =
      if momentum q b=j then factor u r.val a [0] • valueAt H u q a j x else 0 := by
    rw [←hs]
    exact operator_step H m u q x r.val i j hn (l:=[0]) (by simp)
  rw [tag,CTShift.route,Finset.sum_eq_single (momentum q b)]
  · rw [hj,if_pos rfl,valueAt_link]
    rfl
  · intro j _ h
    rw [hj,if_neg h.symm,mul_zero,zero_mul]
  intro h
  exact False.elim (h (hs ▸ reached q i (a:=a) hn))

theorem routed_variation {p : CTVariation L} {b} (h : Uses p b) (hn : b.Nodup) :
    (pencil H m u r q).route () x (tag pulse p) (momentum q b) 0 =
      collect (coefficient H m u r q x) p := by
  induction h with
  | root vs => exact route_start H m u r q x hn
  | insert v vs h ih =>
    obtain ⟨ha,hb,_⟩ := Multiset.nodup_add.mp hn
    rw [collect,←step_collect H m u r q x _ h,←ih hb]
    exact route_insert H m u r q x (k:=v) (ks:=vs) ha _ _
  | add _ _ ih hk => rw [tag,CTShift.route,collect,ih hn,hk hn]
  | neg _ ih => rw [tag,CTShift.route,collect,ih hn]

end UV.BoxLimit.Source

end

/-! The source density before extraction of the translation delta
is a matrix element from the input column to the transferred row.
On the conserving surface this is a based derivative of the
normalized logarithm. No infinite determinant is needed. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
open Classical
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]
variable (H : RootedHopping ι) (m : ℝ) (u : Kind L) (us : List L)
  (q : L → V) (x : RootMomentum)

def radiate (r : Time) :=
  ((pencil H m u r q).route () x (CTVariation.mixed (us.map pulse))
    (momentum q us) 0).trace

def clamp (t : ℝ) : Time := ⟨fraction t,abs_le.mp (by simpa only [Real.norm_eq_abs] using fraction_bound t)⟩

theorem clamp_meas : Measurable clamp := by
  unfold clamp fraction
  fun_prop

theorem clamp_unit {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : (clamp t).val=t := by
  simp [clamp,fraction,max_eq_right ht.1,min_eq_right ht.2]

def density := ∫ t,radiate H m u us q x (clamp t) ∂segment

variable {us}

theorem radiate_eq (hn : us.Nodup) (r : Time) :
    radiate H m u us q x r=(∫ t,closed H m u us ((r,t),q) x ∂cube L) := by
  rw [radiate,←tag_mixed,routed_variation H m u r q x (uses_mixed us) hn,
    closed_average H m u r q x hn]

open UV.CommonSink in
theorem radiate_grid {d : ℝ} (hd : 0<d) (hq : ∀ i,Grid d (point (q i)))
    (hx : Grid d x.2) (hn : us.Nodup) (r : Time) :
    radiate H m u us q x r =
      (collect (fun l => bill u r.val l • (∑' j,windingTerm H m u r q x d l j))
        (.mixed us)).trace := by
  rw [radiate_eq H m u q x hn,closed_images H m u r q x hd hq hx hn]

theorem traced {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (hq : momentum q us=0) :
    (action H u q).rootDensity m (us.map pulse) 0 () x t =
      radiate H m u us q x (clamp t) := by
  rw [radiate,hq,CTAction.rootDensity,dif_pos ht]
  unfold CTShift.density pencil
  have h : clamp t=⟨t,by exact ⟨le_trans (by norm_num) ht.1,ht.2⟩⟩ := Subtype.ext (clamp_unit ht)
  rw [h]

theorem log_jet (hm : 0<m) (hq : momentum q us=0) (S : Finset RootMomentum) (h0 : 0∈S)
    (hs : (action H u q).reach m (us.map pulse) 0 ⊆ S) :
    ctJet (us.map pulse) ((action H u q).basedLog m S () x ⟨0,h0⟩) 0 =
      density H m u us q x := by
  rw [CTAction.based_jet _ hm _ S _ hs,density,segment]
  exact setIntegral_congr_fun measurableSet_Icc fun _ ht => traced H m u q x ht hq

theorem stable_log (hm : 0<m) (hq : momentum q us=0) :
    ∀ᶠ S : Finset RootMomentum in atTop,∀ h0 : (0:RootMomentum)∈S,
      ctJet (us.map pulse) ((action H u q).basedLog m S () x ⟨0,h0⟩) 0 =
        density H m u us q x :=
  (eventually_ge_atTop _).mono fun S hs h0 => log_jet H m u q x hm hq S h0 hs

end UV.BoxLimit.Source

end

/-! Interchange the common fraction law with the charged integral,
including the piecewise-constant extension of a sampled loop.
The needed Fubini hypotheses follow from the absolute raw estimates
before the frequency integration, for both measures. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open UV.CommonSink
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]

def interpolation : Measure Time := segment.map clamp

instance interpolation_prob : IsProbabilityMeasure interpolation :=
  Measure.isProbabilityMeasure_map clamp_meas.aemeasurable

def law (L : Type) [Fintype L] := interpolation.prod (cube L)

instance law_prob : IsProbabilityMeasure (law L) := by
  unfold law
  infer_instance

variable (H : RootedHopping ι) (m : ℝ) (u : Kind L) {us : List L} (q : L → V)

theorem law_average (x : RootMomentum) (hn : us.Nodup)
    (hf : Integrable (fun s => closed H m u us (s,q) x) (law L)) :
    (∫ s,closed H m u us (s,q) x ∂law L)=density H m u us q x := by
  unfold law at hf ⊢
  rw [integral_prod _ hf]
  let g := fun r : Time => ∫ t,closed H m u us ((r,t),q) x ∂cube L
  have hg : AEStronglyMeasurable g (segment.map clamp) :=
    hf.integral_prod_left.aestronglyMeasurable
  change (∫ r,g r ∂segment.map clamp)=_
  rw [integral_map clamp_meas.aemeasurable hg,density]
  exact integral_congr_ae (.of_forall fun t => (radiate_eq H m u q x hn (clamp t)).symm)

variable {m} (hm : 0<m) [Nonempty ι]
include hm

theorem source_control (us : List L) :
    Measurable (fun z : Args L × RootMomentum => closed H m u us z.1 z.2) ∧
      ∃ A : ℝ,∀ s,Raw A (closed H m u us s) := by
  have h := (expression_jet hm (expression u H m us) 0).base
  exact ⟨(ct_loop_bounds (H:=H) (r:=lapse ∘ Prod.fst) (f:=closed H m u us)
    hm (lapse_meas.comp measurable_fst) (fun z => lapse_abs z.1) h).1,
    raw_control H hm (r:=lapse ∘ Prod.fst) (fun z => lapse_abs z.1) h⟩

theorem measured_loop (hn : us.Nodup) (f : RootMomentum → RootMomentum)
    (hf : Measurable f) (hcost : ∀ (A : ℝ) (F : RootMomentum → ℂ),Raw A F →
      Integrable (fun y => F (f y)) ∧ (∫ y,‖F (f y)‖)≤A) :
    Integrable (fun y => density H m u us q (f y)) ∧
    (∫ s,∫ y,closed H m u us (s,q) (f y) ∂volume ∂law L)=∫ y,density H m u us q (f y) := by
  obtain ⟨he,A,ha⟩ := source_control H u hm us
  let F : CTField (Args L) ℂ := fun z y => closed H m u us z (f y)
  have hf' : Measurable (fun z : Args L × RootMomentum => F z.1 z.2) :=
    he.comp (measurable_fst.prodMk (hf.comp measurable_snd))
  have hi := uniform_joint (law L) (F:=F) hf' (fun z => hcost A _ (ha z)) q
  have heq : (fun y => ∫ s,F (s,q) y ∂law L)=ᵐ[volume]
      fun y => density H m u us q (f y) :=
    hi.prod_left_ae.mono fun y hy => law_average H m u q (f y) hn hy
  exact ⟨hi.integral_prod_right.congr heq,(integral_integral_swap hi).trans (integral_congr_ae heq)⟩

theorem continuum_law (hn : us.Nodup) :
    total (law L) (closed H m u us) q=∫ x,density H m u us q x :=
  (measured_loop H u q hm hn id measurable_id (fun _ _ h => ⟨h.joint,h.total⟩)).2

theorem box_law {d : ℝ} (hd : 0<d) (hs : d≤1) (hn : us.Nodup) :
    imageSum (law L) (closed H m u us) d q=boxIntegral d (density H m u us q) := by
  let f : RootMomentum → RootMomentum := fun y => (y.1,floorAt d y.2+0)
  have hf : Measurable f := measurable_fst.prodMk
    (((floor_meas d).comp measurable_snd).add measurable_const)
  obtain ⟨hi,he⟩ := measured_loop H u q hm hn f hf (fun _ _ h => h.grid d hd hs 0)
  obtain ⟨_,_,ha⟩ := source_control H u hm us
  rw [show boxIntegral d (density H m u us q)=∫ y,density H m u us q (f y) from
    (integral_prod_symm _ hi).symm,←he]
  exact integral_congr_ae (.of_forall fun s =>
    (integral_prod_symm _ ((ha (s,q)).grid d hd hs 0).1).symm)

end UV.BoxLimit.Source

end

/-! Inputs to the limit theorem are raw marked actions. For a loop,
the only combinatorial data are the list of distinct legs, the kind
of each mark and incidence at the corner. The winding and continuum
coefficients use the very same derivative. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]
  (M : GradedMatterModel ι) {k : L → Role}

inductive CornerData (k : L → Role) where
  | external (h : ∀ i,k i=.free)
  | loop (u : Kind L) (us : List L) (hn : us.Nodup) (h : Incident u us k)

def CornerData.limitValue : CornerData k → (L → V) → ℂ
  | .external _ => fun _ => 1
  | .loop u us _ _ => fun q => ∫ x,density M.rooted M.mass u us q x

def CornerData.boxValue : CornerData k → ℝ → (L → V) → ℂ
  | .external _ => fun _ _ => 1
  | .loop u us _ _ => fun d q => boxIntegral d (density M.rooted M.mass u us q)

def CornerData.envelope : CornerData k → ℝ → (L → V) → ℂ
  | .external _ => fun _ _ => 1
  | .loop u us _ _ => imageSum (law L) (closed M.rooted M.mass u us)

variable [Nonempty ι]

theorem CornerData.components (D : CornerData k) :
    Components M k (D.envelope M) (D.limitValue M) := by
  cases D with
  | external h => exact .openLine h
  | loop u us hn h =>
    have he : (fun q => ∫ x,density M.rooted M.mass u us q x)=
        total (law L) (closed M.rooted M.mass u us) :=
      funext fun q => (continuum_law M.rooted u q M.mass_pos hn).symm
    rw [limitValue,he]
    exact .cycle (law L) lapse_meas lapse_abs (expression u M.rooted M.mass us)
      (assembled M.rooted M.mass u hn h)

theorem CornerData.on_grid (D : CornerData k) {d : ℝ} (hd : 0<d) (hs : d≤1) :
    D.envelope M d=D.boxValue M d := by
  cases D with
  | external h => rfl
  | loop u us hn h => exact funext fun q => box_law M.rooted u q M.mass_pos hd hs hn

end UV.BoxLimit.Source

end

/-! Thermodynamic limit at fixed nonexceptional transfers, with joint
external packets, and at arbitrary charged two-point momenta. All
three limits start at the concrete Fourier source. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open UV.CommonSink
local notation "V" => OSFourSpace

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)
variable (L : E → CTPhoton) {T : Type} [Fintype T] [DecidableEq T]
local notation "Corner" => Option (Fin n)
local notation "End" => E × Bool
local notation "Leg" => (E × Bool) ⊕ T

open scoped SchwartzMap
variable {v a : ℝ} (g : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (M : GradedMatterModel ι)
  (D : (c : Option (Fin n)) → CornerData (chargeRole G L c (T:=T)))
  {d : ℕ → ℝ}


variable {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
local notation "Active" => (X × (Fin n → V)) × Chart R

local notation "values" => (fun c => CornerData.limitValue M (D c))
local notation "boxes" => (fun c => CornerData.boxValue M (D c))

theorem box_eq {δ : ℝ} (hd : 0<δ) (hs : δ≤1) :
    (fun c => (D c).envelope M δ)=fun c => (D c).boxValue M δ :=
  funext fun c => (D c).on_grid M hd hs

include hv ha

theorem source_fixed {b : ℕ → Fin n → V} {t : Fin n → V}
    (h : MeshData G d b t) {x : ℕ → X} {u : X} (hu : Tendsto x atTop (𝓝 u))
    {y : Active → T → V} (hy : Continuous y) {w : Active → ℂ}
    (hw : Amplitude M g a (transfer G R) w) :
    Tendsto (fun i => ∫ z,chargedBox (transfer G R) y w boxes (d i) ((x i,b i),emit (d i) ∘ z) *
        (direct G g L a (R.flow (b i) (emit (d i) ∘ z)) : ℂ)
      ∂Measure.pi (fun _ : R.Chord => ticks (d i))) atTop
      (𝓝 (∫ z,charged (transfer G R) y w values ((u,t),z) * (direct G g L a (R.flow t z) : ℂ))) := by
  refine (thermodynamic_fixed G R L g hv ha M (fun c => (D c).components M) h hu hy hw).congr' ?_
  filter_upwards with i
  simp only [chargedBox,box_eq G L M D (h.positive i) (h.small i)]

theorem source_packets {J : Type} [Fintype J] (ψ : 𝓢(G.Transfers × (J → V),ℂ))
    (hd : ∀ i,0<d i) (hs : ∀ i,d i≤1) (ht : Tendsto d atTop (𝓝 0))
    {y : G.PacketSpace R J → T → V} (hy : Continuous y)
    {w : G.PacketSpace R J → ℂ} (hw : Amplitude M g a (readFlow G R) w) :
    Tendsto (fun i => ∫ z,tested G R g L ψ
        (chargedBox (readFlow G R) y w boxes (d i)) (emitPacket G R (d i) z) (a:=a)
      ∂packetMeasure G R J (d i)) atTop
      (𝓝 (∫ z,tested G R g L ψ (charged (readFlow G R) y w values) z (a:=a))) := by
  refine (thermodynamic_packets G R L g hv ha M (fun c => (D c).components M) ψ hd hs ht hy hw).congr' ?_
  filter_upwards with i
  simp only [chargedBox,box_eq G L M D (hd i) (hs i)]

theorem source_two_point (h : G.marked=∅) {ρ : ℕ → ℝ} (hp : ∀ i,1≤ρ i)
    (ht : Tendsto ρ atTop atTop)
    {x : ℕ → V} {u : V} (hu : Tendsto x atTop (𝓝 u))
    {y : ((V × (Fin n → V)) × Chart R) → T → V} (hy : Continuous y) {w : ((V × (Fin n → V)) × Chart R) → ℂ}
    (hw : Amplitude M g a (transfer G R) w) :
    let δ := fun i => reciprocal (ρ i)
    Tendsto (fun i => ∫ z,chargedBox (transfer G R) y w boxes (δ i) ((x i,0),emit (δ i) ∘ z) *
        (direct G g L a (R.flow 0 (emit (δ i) ∘ z)) : ℂ)
      ∂Measure.pi (fun _ : R.Chord => ticks (δ i))) atTop
      (𝓝 (∫ z,charged (transfer G R) y w values ((u,0),z) * (direct G g L a (R.flow 0 z) : ℂ))) := by
  intro δ
  refine (thermodynamic_two_point G R L g hv ha M (fun c => (D c).components M) h hp ht hu hy hw).congr' ?_
  filter_upwards with i
  simp only [δ,chargedBox,box_eq G L M D ((reciprocal_positive (hp i)).1) ((reciprocal_positive (hp i)).2)]

end UV.BoxLimit.Source

end

/-! Evaluate the physical spatial Fourier normalization directly on
the source jet, after integrating all mark fractions. For each sampled
charged mode the lifts can be taken before the joint trace, while the
geometric-time momentum always remains continuous. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open UV.CommonSink
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]
  (H : RootedHopping ι) {m : ℝ} (u : Kind L) {us : List L} (q : L → V)

theorem density_grid {d : ℝ} (hd : 0<d) (hq : ∀ i,Grid d (point (q i)))
    (hn : us.Nodup) (j : Mode) (t : ℝ) :
    density H m u us q (t,node d j)=∫ r : ℝ,
      (collect (fun l => bill u (clamp r).val l •
        (∑' w,windingTerm H m u (clamp r) q (t,node d j) d l w))
        (.mixed us)).trace ∂segment := by
  have hj : Grid d (node d j) := fun i => ⟨j i,rfl⟩
  exact integral_congr_ae (.of_forall fun r => radiate_grid H m u q (t,node d j) hd hq hj hn _)

variable [Nonempty ι] (hm : 0<m)
include hm

theorem normalized_box {R : ℝ} (hR : 1≤R) (hn : us.Nodup) :
    ((2*Real.pi)⁻¹ ^ 3 : ℝ) • boxIntegral (reciprocal R) (density H m u us q) =
      ((2*Real.pi*R)⁻¹ ^ 3 : ℝ) •
      (∑' j : Mode,∫ t : ℝ,density H m u us q (t,node (reciprocal R) j)) := by
  obtain ⟨hd,hs⟩ := reciprocal_positive hR
  let d := reciprocal R
  let f : RootMomentum → RootMomentum := fun y => (y.1,floorAt d y.2+0)
  have hf : Measurable f := measurable_fst.prodMk
    (((floor_meas d).comp measurable_snd).add measurable_const)
  have hi := (measured_loop H u q hm hn f hf (fun _ _ h => h.grid d hd hs 0)).1
  have hg : Integrable (fun y => freq (density H m u us q) (floorAt d y+0)) :=
    hi.integral_prod_right
  simp only [add_zero] at hg
  have he : boxIntegral d (density H m u us q) =
      d^3 • (∑' j : Mode,∫ t : ℝ,density H m u us q (t,node d j)) := by
    simp only [boxIntegral,sumAt,add_zero]
    exact floor_sum hd _ hg
  rw [he,smul_smul,reciprocal_volume]

theorem normalized_space (hn : us.Nodup) :
    ((2*Real.pi)⁻¹ ^ 3 : ℝ) • (∫ x,density H m u us q x)=
      ((2*Real.pi)⁻¹ ^ 3 : ℝ) • (∫ p,∫ t : ℝ,density H m u us q (t,p)) :=
  congrArg (fun z : ℂ => ((2*Real.pi)⁻¹ ^ 3 : ℝ) • z)
    (integral_prod_symm _ (measured_loop H u q hm hn id measurable_id
      (fun _ _ h => ⟨h.joint,h.total⟩)).1)

end UV.BoxLimit.Source

end

/-! Construct the source at a corner from an oriented photon graph.
A self-edge supplies two distinct labels. Transverse labels carry
the projector indices. The low scalar end is temporal and the
longitudinal coupling is expanded in the unit spatial frame.
The scalar endpoint phase only contributes on an open line. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open UV.SectorPlane.CTPacketGraph
variable {E T : Type} {n : ℕ} [Fintype E] [Fintype T] [DecidableEq T]
  (G : CTPacketGraph E n) (L : E → CTPhoton)
local notation "End" => E × Bool
local notation "Corner" => Option (Fin n)
local notation "Leg" => (E × Bool) ⊕ T

def componentKind (e : CTPhoton) (s : Bool) (a : Fin 3) : Option (Fin 3) :=
  match e with
  | .transverse i j => some (if s then j else i)
  | .coulomb l r => match (if s then r else l) with
    | .low => none
    | _ => some a

theorem component_chosen (e : CTPhoton) (s : Bool) (a : Fin 3)
    (h : role e false s≠.free) : chosen (componentKind e s a)=role e false s := by
  cases e with
  | transverse i j => rfl
  | coulomb l r => cases s <;> cases l <;> cases r <;> first | rfl | exact (h rfl).elim

variable (indices : E × Bool → Fin 3) (outer : Kind T) (test : Finset T)

def polarizations : Kind Leg
  | .inl j => componentKind (L j.1) j.2 (indices j)
  | .inr i => outer i

open Classical in
def labels (c : Corner) : Finset Leg :=
  Finset.univ.filter (fun j => Sum.elim (fun e => corner G e=c) (fun i => i∈test) j)

omit [Fintype E] [Fintype T] [DecidableEq T] in
theorem open_free {c : Corner} (hc : G.openEnd c=true) :
    ∀ j : Leg,chargeRole G L c j=.free := by
  intro j
  cases j with
  | inl e => simp [chargeRole,hc,role]
  | inr => rfl

omit [DecidableEq T] in
theorem graph_incident {c : Corner} (hc : G.openEnd c=false) :
    Incident (polarizations L indices outer) (labels G test c).toList (chargeRole G L c) := by
  intro j hj
  cases j with
  | inr i => exact (hj rfl).elim
  | inl e =>
    have he : corner G e=c := by
      by_contra h
      exact hj (by simp [chargeRole,h])
    simp only [chargeRole,he,if_true,hc] at hj ⊢
    exact ⟨by simp [labels,he],component_chosen _ _ _ hj⟩

def fromGraph (c : Corner) : CornerData (chargeRole G L c (T:=T)) :=
  if h : G.openEnd c=true then .external (open_free G L h)
  else .loop (polarizations L indices outer) (labels G test c).toList
    (Finset.nodup_toList _) (graph_incident G L indices outer test (Bool.eq_false_iff.mpr h))

end UV.BoxLimit.Source

end

/-! The based logarithm can be computed entirely with modes in the
given spatial box. Every Fourier successor of a grid state is on
the same grid, so a finite restriction realizing the mixed jet exists
already inside that grid. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
open Classical
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]
variable (H : RootedHopping ι) (m : ℝ) (u : Kind L) (q : L → V)
  {d : ℝ} (hq : ∀ i,Grid d (point (q i)))

include hq

omit [DecidableEq L] in
theorem targets_grid {k : RootMomentum} (hk : Grid d k.2)
    {j : RootMomentum} (hj : j∈targets q k) : Grid d j.2 := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hj
  unfold incoming
  rw [sub_eq_add_neg]
  exact hk.add (total_grid q hq a.val).neg

theorem all_grid (p : CTVariation (L → ℝ)) {k : RootMomentum} (hk : Grid d k.2) :
    let U := (action H u q).source m (r:=fun _ => 0) measurable_const (by simp)
    ∀ j∈U.needed p k, Grid d j.2 := by
  intro U
  induction p generalizing k with
  | root vs =>
    intro j hj
    have hh : j=k := Finset.mem_singleton.mp hj
    exact hh.symm ▸ hk
  | add a b ha hb =>
    intro j hj
    rw [CTShift.needed] at hj
    rcases Finset.mem_union.mp hj with h | h
    · exact ha hk j h
    exact hb hk j h
  | neg a ha => exact ha hk
  | insert v vs b ih =>
    intro j hj
    rw [CTShift.needed] at hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hk
    rcases Finset.mem_union.mp hj with hj | hj
    · exact targets_grid q hq hk hj
    obtain ⟨l,hl,hj⟩ := Finset.mem_biUnion.mp hj
    exact ih (k:=l) (targets_grid q hq hk hl) j hj

theorem grid_logarithm (us : List L) (hm : 0<m) (h0 : momentum q us=0)
    (x : RootMomentum) (hx : Grid d x.2) :
    let A := action H u q
    ∃ (S : Finset RootMomentum) (hs : (0:RootMomentum)∈S),
      (∀ j∈S,Grid d (x+j).2) ∧
      (∀ᶠ y in 𝓝 (0:L → ℝ), Complex.exp (∑ k,A.basedLog m S () x k y) =
        (A.base m S () x y+A.spatialPart S () x y).det/(A.base m S () x y).det) ∧
      ctJet (us.map pulse) (A.basedLog m S () x ⟨0,hs⟩) 0=density H m u us q x := by
  intro A
  let p := CTVariation.mixed (us.map pulse)
  let S := A.reach m (us.map pulse) 0
  have hs : 0∈S :=
    (A.source m (r:=fun _ => 0) measurable_const (by simp)).mem_needed p 0
  refine ⟨S,hs,?_,A.normalized hm S () x,log_jet H m u q x hm h0 S hs (Finset.Subset.refl _)⟩
  intro j hj
  exact hx.add (all_grid H m u q hq p (k:=0) (grid_zero _) j hj)

end UV.BoxLimit.Source

end

