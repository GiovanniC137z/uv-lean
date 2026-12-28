import UV.ZeroBoxDerivedSupport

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
