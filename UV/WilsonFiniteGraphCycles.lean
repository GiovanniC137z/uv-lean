import UV.WilsonFiniteGraphRouting
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-! The actual closed permutation of the finite determinant splits into
one-slot traces and ordered cycles. Each long cycle has one representative,
and its last hop returns to its first. -/

noncomputable section
namespace UV.WilsonCharge

open Classical Finset Equiv

namespace ClosedVisitPermutation

variable {V : Type*} [Fintype V] [DecidableEq V] (τ : Perm V) (axis : V → Fin 4)

abbrev Orbit := Quotient (Perm.SameCycle.setoid τ)
abbrev LongOrbit := {a : Orbit τ // τ a.out ≠ a.out}
abbrev Fixed (j : Fin 4) := {v : V // τ v = v ∧ axis v = j}

def word (a : LongOrbit τ) := τ.toList a.val.out

theorem word_length (a : LongOrbit τ) : 2 ≤ (word τ a).length :=
  Perm.two_le_length_toList_iff_mem_support.mpr (Perm.mem_support.mpr a.property)

def atVisit (a : LongOrbit τ) (i : Fin (word τ a).length) : V := (word τ a).get i

private theorem same_orbit (a : LongOrbit τ) (i : Fin (word τ a).length) :
    τ.SameCycle a.val.out (atVisit τ a i) :=
  (τ.mem_toList_iff.mp (List.get_mem (word τ a) i)).1

private theorem orbit_atVisit (a : LongOrbit τ) (i : Fin (word τ a).length) :
    (Quotient.mk (Perm.SameCycle.setoid τ) (atVisit τ a i) : Orbit τ) = a.val :=
  (Quotient.sound (same_orbit τ a i).symm).trans (Quotient.out_eq _)

private theorem moved (a : LongOrbit τ) (i : Fin (word τ a).length) : τ (atVisit τ a i) ≠ atVisit τ a i :=
  fun fix => a.property ((same_orbit τ a i).apply_eq_self_iff.mpr fix)

def nextIndex (a : LongOrbit τ) (i : Fin (word τ a).length) : Fin (word τ a).length :=
  ⟨(i.val + 1) % (word τ a).length, Nat.mod_lt _ (lt_of_lt_of_le (by decide : 0 < 2) (word_length τ a))⟩

theorem atVisit_next (a : LongOrbit τ) (i : Fin (word τ a).length) :
    atVisit τ a (nextIndex τ a i) = τ (atVisit τ a i) := by
  have nxt := List.next_getElem (word τ a) (τ.nodup_toList a.val.out) i.val i.isLt
  exact nxt.symm.trans (τ.next_toList_eq_apply a.val.out _ (List.get_mem _ i))

def index : ((j : Fin 4) × Fixed τ axis j) ⊕ ((a : LongOrbit τ) × Fin (word τ a).length) → V
  | .inl v => v.2.val
  | .inr v => atVisit τ v.1 v.2

theorem index_bijective : Function.Bijective (index τ axis) := by
  constructor
  · intro a b eq
    rcases a with ⟨j,a⟩ | ⟨u,i⟩ <;> rcases b with ⟨k,b⟩ | ⟨v,l⟩
    · change a.val = b.val at eq
      have jk : j = k := a.property.2.symm.trans ((congrArg axis eq).trans b.property.2)
      subst k
      cases Subtype.ext eq
      rfl
    · change a.val = atVisit τ v l at eq
      exact ((moved τ v l) (eq ▸ a.property.1)).elim
    · change atVisit τ u i = b.val at eq
      exact ((moved τ u i) (eq.symm ▸ b.property.1)).elim
    · change atVisit τ u i = atVisit τ v l at eq
      have uv : u = v := Subtype.ext ((orbit_atVisit τ u i).symm.trans
        ((congrArg (Quotient.mk (Perm.SameCycle.setoid τ)) eq).trans (orbit_atVisit τ v l)))
      subst v
      cases (τ.nodup_toList u.val.out).get_inj_iff.mp eq
      rfl
  · intro v
    by_cases fixed : τ v = v
    · exact ⟨.inl ⟨axis v, v, fixed, rfl⟩, rfl⟩
    · let q : Orbit τ := Quotient.mk _ v
      have same : τ.SameCycle q.out v := Quotient.exact (Quotient.out_eq q)
      let a : LongOrbit τ := ⟨q, fun h => fixed (same.apply_eq_self_iff.mp h)⟩
      have mem : v ∈ word τ a := τ.mem_toList_iff.mpr ⟨same, Perm.mem_support.mpr a.property⟩
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
      exact ⟨.inr ⟨a,i⟩, hi⟩

def equiv := Equiv.ofBijective (index τ axis) (index_bijective τ axis)

instance orbitFintype : Fintype (LongOrbit τ) := Fintype.ofFinite _

/-- The signed closed coefficient has one factor for every actual fixed
point or hop in a long word. This holds for any spin/momentum labels and
matrix entries. Applying it to the inverse permutation gives the row and
column orientation of the charged determinant expansion. -/
theorem closed_product (F : V → V → ℂ) :
    (∏ v, F v (τ v)) =
      (∏ j, ∏ a : Fixed τ axis j, F a.val a.val) *
      ∏ u : LongOrbit τ, ∏ i, F (atVisit τ u i) (atVisit τ u (nextIndex τ u i)) := by
  rw [← (equiv τ axis).prod_comp (fun v => F v (τ v)), Fintype.prod_sum_type,
    Fintype.prod_sigma, Fintype.prod_sigma]
  congr 1
  · apply prod_congr rfl
    intro j _
    apply prod_congr rfl
    intro a _
    exact congrArg (F a.val) a.property.1
  · apply prod_congr rfl
    intro u _
    apply prod_congr rfl
    intro i _
    exact congrArg (F _) (atVisit_next τ u i).symm

end ClosedVisitPermutation
end UV.WilsonCharge
