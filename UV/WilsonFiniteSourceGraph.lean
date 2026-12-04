import UV.WilsonFiniteGraphCycles
import UV.WilsonFiniteGraphAmplitude

/-! Coordinates for every source word. The input is the permutation in
the closed determinant coefficient, the lengths of its open paths, and
the marked, directed vertices of the Wick pairing. -/

noncomputable section
namespace UV.WilsonCharge

open Classical Equiv Finset UV.FurtherCurvatureShell

abbrev SourceVisit {o : ℕ} (d : ℕ) (c : Fin o → ℕ) := Fin d ⊕ ((i : Fin o) × Fin (c i))

structure SourceGraph (d n x o : ℕ) (c : Fin o → ℕ) where
  closed : Perm (Fin d)
  hop : SourceVisit d c → Fin 4 × Bool
  incoming : Fin n → SourceVisit d c
  outgoing : Fin n → SourceVisit d c
  externalHop : Fin x → SourceVisit d c
  externalMode : Fin x → TorusMode
  firstMode : Fin o → TorusMode
  lastMode : Fin o → TorusMode

namespace SourceGraph
open ClosedVisitPermutation
variable {d n x o : ℕ} {c : Fin o → ℕ} (S : SourceGraph d n x o c)

def closedAxis (v : Fin d) := (S.hop (.inl v)).1
abbrev cyclePerm := S.closed⁻¹
abbrev short (j : Fin 4) := Fintype.card (Fixed S.cyclePerm S.closedAxis j)
abbrev longCount := Fintype.card (LongOrbit S.cyclePerm)
def orbitAt := (Fintype.equivFin (LongOrbit S.cyclePerm)).symm
def extra (i : Fin S.longCount) := (word S.cyclePerm (S.orbitAt i)).length - 2
def longIndex (i : Fin S.longCount) : Fin (S.extra i + 2) ≃ Fin (word S.cyclePerm (S.orbitAt i)).length :=
  finCongr (Nat.sub_add_cancel (word_length S.cyclePerm (S.orbitAt i)) :
    S.extra i + 2 = (word S.cyclePerm (S.orbitAt i)).length)

def fixedIndex (j : Fin 4) := (Fintype.equivFin (Fixed S.cyclePerm S.closedAxis j)).symm

def layout : VisitSlot S.short S.extra c ≃ SourceVisit d c :=
  let fixed := Equiv.sigmaCongrRight S.fixedIndex
  let long := Equiv.sigmaCongr S.orbitAt S.longIndex
  (Equiv.sumAssoc _ _ _).symm.trans (((fixed.sumCongr long).trans
    (ClosedVisitPermutation.equiv S.cyclePerm S.closedAxis)).sumCongr (Equiv.refl _))

def diagram : VisitGraph n x S.longCount o S.short S.extra c where
  longAxis i a := (S.hop (S.layout (.inr (.inl ⟨i,a⟩)))).1
  chainAxis i a := (S.hop (.inr ⟨i,a⟩)).1
  direction v := (S.hop (S.layout v)).2
  incoming i := S.layout.symm (S.incoming i)
  outgoing i := S.layout.symm (S.outgoing i)
  externalHop i := S.layout.symm (S.externalHop i)
  externalMode := S.externalMode
  firstMode := S.firstMode
  lastMode := S.lastMode

theorem layout_axis (v : VisitSlot S.short S.extra c) :
    S.diagram.axis v = (S.hop (S.layout v)).1 := by
  rcases v with ⟨j,a⟩ | (⟨i,a⟩ | ⟨i,a⟩)
  · exact (S.fixedIndex j a).property.2.symm
  · rfl
  · rfl

def longVisit (i : Fin S.longCount) (a : Fin (S.extra i + 2)) : Fin d :=
  atVisit S.cyclePerm (S.orbitAt i) (S.longIndex i a)

theorem layout_long (i : Fin S.longCount) (a : Fin (S.extra i + 2)) :
    S.layout (.inr (.inl ⟨i,a⟩)) = .inl (S.longVisit i a) := rfl

theorem longVisit_next (i : Fin S.longCount) (a : Fin (S.extra i + 2)) :
    S.closed (S.longVisit i (a + 1)) = S.longVisit i a := by
  have atNext : S.longIndex i (a + 1) = nextIndex S.cyclePerm (S.orbitAt i) (S.longIndex i a) := by
    apply Fin.ext
    change (a.val + (1 : Fin (S.extra i + 2)).val) % (S.extra i + 2) =
      (a.val + 1) % (word S.cyclePerm (S.orbitAt i)).length
    rw [Fin.val_one]
    exact congrArg (fun m => (a.val+1) % m) (Nat.sub_add_cancel (word_length _ _))
  unfold longVisit
  rw [atNext, atVisit_next]
  exact S.closed.apply_symm_apply _

/-- The column of each closed determinant factor is the next row on
its own cycle, including the wrap at the last hop. Open paths retain the
order of the actual matrix-power word. -/
theorem closed_labels {α : Type*} (q : Fin d → α) :
    (∀ j a, q (S.closed (S.fixedIndex j a).val) = q (S.fixedIndex j a).val) ∧
      ∀ i a, q (S.closed (S.longVisit i (a+1))) = q (S.longVisit i a) := by
  constructor
  · intro j a
    have eq := (S.fixedIndex j a).property.1
    exact congrArg q (S.closed.symm_apply_eq.mp eq).symm
  · intro i a
    rw [S.longVisit_next]

end SourceGraph
end UV.WilsonCharge
