import UV.ZeroBoxDerivedInsertion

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
