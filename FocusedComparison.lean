import UV.CTFinishJets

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
      collect,before_mark,collect_combine]
    rfl
  | add p q ha hb => simp only [CTVariation.diff,collect,ha,hb]
  | neg p ha => simp only [CTVariation.diff,collect,ha]

theorem mark_commute (i j : L) (F : Word L → A) :
    mark i (mark j F)=mark j (mark i F) := by
  funext l
  induction l generalizing F with
  | nil => rfl
  | cons a l ih =>
    change before a (mark i (mark j F)) l=before a (mark j (mark i F)) l
    simp only [before_mark,combine,before,mark_combine,mark]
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
    · simpa using Uses.insert i (v::vs) h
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

