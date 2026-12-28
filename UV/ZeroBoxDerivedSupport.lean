import UV.ZeroBoxDerivedOrder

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
