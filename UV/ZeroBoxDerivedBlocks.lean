import UV.ZeroBoxDerivedContact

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
