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
