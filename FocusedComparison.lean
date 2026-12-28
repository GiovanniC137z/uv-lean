import UV.CTFinishJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import UV.ZeroBoxSegment
import UV.ZeroBoxMatch
import UV.ZeroBoxPlace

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
      exact_mod_cast (le_top : (2:ℕ∞) ≤ ⊤)) w v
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
local notation "Mat" => Matrix ι ι ℂ
attribute [local instance] rootedSlotMeasurable rootedSlotBorel

abbrev Kind (L : Type) := L → Option (Fin 3)
def dir (u : Kind L) (i : L) := axis ((u i).getD 0)
def dirs (u : Kind L) (l : List L) (j : Fin l.length) := dir u (l.get j)
def vec (u : Kind L) (i : L) := (dir u i).val

variable (f : 𝓢(Spatial,Mat)) (u : Kind L)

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

