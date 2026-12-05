import UV.MarkedFourierExhaustion
import Mathlib.Data.List.Flatten

/-! The actual labelled Duhamel words provide their prefix routing,
unit polarizations, linear marks, and contacts. Occurrence labels are
distinct even if the numerical Fourier probes repeat. -/

noncomputable section

open MeasureTheory Set Real UV.SectorPlane
namespace UV.MarkedRoot.OrderedAction

variable {I L : ℕ} {b : NormalReciprocalBasis} {H : Type*} [Fintype H] [DecidableEq H]

def labelEnds {α : Type*} : Label α → List α
  | .inl h => [h]
  | .inr (h,g) => [h,g]

/-- One finite ordered component on each loop. The two slots of a contact
are kept in the printed order. The final heat segment is included. -/
structure DuhamelWords (I L : ℕ) (H : Type*) where
  labels : Fin L → List (Label (End I H))
  distinct : ∀ i, ((labels i).flatMap labelEnds).Nodup
  slots : ∀ i, Fin ((labels i).length+1) → Slot
  root : Fin L → Bool
  vector : Fin L → Bool

variable (W : DuhamelWords I L H)

abbrev DuhamelWords.LinearIndex (i : Fin L) := {j : Fin (W.labels i).length // ((W.labels i).get j).isLeft}

abbrev DuhamelWords.ContactIndex (i : Fin L) := {j : Fin (W.labels i).length // ¬ ((W.labels i).get j).isLeft}

def DuhamelWords.linearCount (i : Fin L) := Fintype.card (W.LinearIndex i)

def DuhamelWords.contactCount (i : Fin L) := Fintype.card (W.ContactIndex i)

omit [Fintype H] [DecidableEq H] in
theorem DuhamelWords.insertion_count (i : Fin L) :
    (W.labels i).length = W.linearCount i + W.contactCount i := by
  have h := Fintype.card_subtype_le (fun j : Fin (W.labels i).length => ((W.labels i).get j).isLeft = true)
  unfold DuhamelWords.linearCount DuhamelWords.contactCount
  rw [Fintype.card_subtype_compl, Nat.add_sub_of_le h]
  simp

/-- Prefix readout from the ordered letters, including both ends of
each contact at the same insertion. -/
def DuhamelWords.seen (i : Fin L) (j : Fin ((W.labels i).length+1)) : Finset (End I H) :=
  ((W.labels i).take j.val |>.flatMap labelEnds).toFinset

private theorem list_finset_sum {α A : Type*} [DecidableEq α] [AddCommMonoid A]
    (f : α → A) (l : List α) (hl : l.Nodup) :
    ∑ e ∈ l.toFinset, f e = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := List.nodup_cons.mp hl
    have hmem : a ∉ l.toFinset := by simpa using ha.1
    rw [List.toFinset_cons, Finset.sum_insert hmem, ih ha.2]
    rfl

def endpointProbes (ext : H → NormalReciprocalLattice b) (hext : H → UnitVector OSFourSpace)
    (p : Fin I → NormalReciprocalLattice b) (u v : Fin I → UnitVector OSFourSpace) : Probes b (End I H) where
  mode := incidence ext p
  axis e := match e with
    | .inl h => hext h
    | .inr (i,true) => u i
    | .inr (i,false) => v i
  amplitude _ := 1

omit [Fintype H] [DecidableEq H] in
private theorem list_transfer_sum (A : Probes b (End I H)) (l : List (Label (End I H))) :
    ((l.flatMap labelEnds).map A.mode).sum = (l.map (transfer A)).sum := by
  induction l with
  | nil => simp
  | cons h l ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
    cases h with
    | inl h => simp [labelEnds,transfer]
    | inr hg => rcases hg with ⟨h,g⟩; simp [labelEnds,transfer]

omit [Fintype H] in
/-- The prefix is the literal accumulated momentum of the ordered action
and each contact contributes its two routed Fourier transfers. -/
theorem DuhamelWords.prefix_sum (A : Probes b (End I H)) (i : Fin L)
    (j : Fin ((W.labels i).length+1)) :
    ∑ e ∈ W.seen i j, A.mode e = (((W.labels i).take j.val).map (transfer A)).sum := by
  unfold DuhamelWords.seen
  rw [list_finset_sum, list_transfer_sum]
  exact (W.distinct i).sublist ((List.take_sublist _ _).flatMap _)

def DuhamelWords.routing (a : OSFourSpace) (ha : a∉NormalReciprocalLattice b)
    (ext : H → NormalReciprocalLattice b) (u v : Fin I → UnitVector OSFourSpace) : RootRouting I L b :=
  incidenceRouting a ha W.root (fun i => (W.labels i).length) W.linearCount
    (fun i => (W.labels i).length) ext W.seen u v

theorem DuhamelWords.routing_shift (a : OSFourSpace) (ha : a∉NormalReciprocalLattice b)
    (ext : H → NormalReciprocalLattice b) (hext : H → UnitVector OSFourSpace)
    (p : Fin I → NormalReciprocalLattice b) (u v : Fin I → UnitVector OSFourSpace)
    (i : Fin L) (j : Fin ((W.labels i).length+1)) (k : NormalReciprocalLattice b) :
    let R := W.routing a ha ext u v
    (k:OSFourSpace) + R.shift i p j =
      ((k - (((W.labels i).take j.val).map (transfer (endpointProbes ext hext p u v))).sum :
        NormalReciprocalLattice b) : OSFourSpace) := by
  intro R
  change (k:OSFourSpace) + ((-prefixShift (W.seen i j) ext p : NormalReciprocalLattice b):OSFourSpace) = _
  rw [← Submodule.coe_add, ← sub_eq_add_neg, prefixShift]
  exact congrArg (fun z : NormalReciprocalLattice b => ((k-z:NormalReciprocalLattice b):OSFourSpace))
    (W.prefix_sum (endpointProbes ext hext p u v) i j)

omit [DecidableEq H] in
private theorem endpoint_norm_le (ext : H → NormalReciprocalLattice b)
    (p : Fin I → NormalReciprocalLattice b) (e : End I H) :
    ‖(incidence ext p e : OSFourSpace)‖ ≤
      (∑ h, ‖(ext h:OSFourSpace)‖) + ∑ i, ‖(p i:OSFourSpace)‖ := by
  cases e with
  | inl h =>
    apply le_trans (Finset.single_le_sum (fun j _ => norm_nonneg (ext j:OSFourSpace)) (Finset.mem_univ h))
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  | inr e =>
    rcases e with ⟨i,s⟩
    have h := Finset.single_le_sum (s := Finset.univ)
      (fun j _ => norm_nonneg (p j:OSFourSpace)) (Finset.mem_univ i)
    cases s <;> simp only [incidence,Submodule.coe_neg,norm_neg] <;>
      exact h.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _))

private theorem right_of_not_left {α β : Type*} (x : α ⊕ β) (hx : ¬x.isLeft) : x.isRight := by
  cases x <;> simp_all

/-- The Marks object is obtained from the actual word. In a linear
vertex the `segment` is the momentum immediately after its Fourier shift,
as prescribed by `OrderedAction.vertex`. -/
def DuhamelWords.marks (a : OSFourSpace) (ha : a∉NormalReciprocalLattice b)
    (ext : H → NormalReciprocalLattice b) (hext : H → UnitVector OSFourSpace)
    (u v : Fin I → UnitVector OSFourSpace) : Marks (W.routing a ha ext u v) where
  quadratic := W.contactCount
  order_eq := W.insertion_count
  vector := W.vector
  segment i h := ((Fintype.equivFin (W.LinearIndex i)).symm h).val.succ
  linearSlots i h :=
    let j := ((Fintype.equivFin (W.LinearIndex i)).symm h).val
    (W.slots i j.castSucc, W.slots i j.succ)
  linearPolarization i h :=
    let j := (Fintype.equivFin (W.LinearIndex i)).symm h
    (endpointProbes ext hext (fun _ => 0) u v).axis (((W.labels i).get j.val).getLeft j.property)
  momentum i h p :=
    let j := (Fintype.equivFin (W.LinearIndex i)).symm h
    incidence ext p (((W.labels i).get j.val).getLeft j.property)
  momentum_le _ _ p := endpoint_norm_le ext p _
  contactSlots i h :=
    let j := ((Fintype.equivFin (W.ContactIndex i)).symm h).val
    (W.slots i j.castSucc, W.slots i j.succ)
  firstPolarization i h :=
    let j := (Fintype.equivFin (W.ContactIndex i)).symm h
    let l := (W.labels i).get j.val
    (endpointProbes ext hext (fun _ => 0) u v).axis (l.getRight (right_of_not_left l j.property)).1
  secondPolarization i h :=
    let j := (Fintype.equivFin (W.ContactIndex i)).symm h
    let l := (W.labels i).get j.val
    (endpointProbes ext hext (fun _ => 0) u v).axis (l.getRight (right_of_not_left l j.property)).2

end UV.MarkedRoot.OrderedAction
