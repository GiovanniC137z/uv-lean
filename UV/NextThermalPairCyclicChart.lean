import UV.NextThermalPairFiniteGraphs
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Cyclic coordinates for the actual permutation extracted from a
physical CAR matching. The chart follows its successor, rather than an
arbitrary enumeration of its finite vertex set. -/

noncomputable section
open Classical
namespace UV.ThermalPair.Smeared.Interaction.Cube

private theorem cycle_list_mem {n : ℕ} (σ : PairPermutation n) (c : PairCycle σ) (i : Fin n) :
    i∈σ.val.toList c.out ↔ UV.FermionWick.cycleClass σ.val i=c := by
  rw [Equiv.Perm.mem_toList_iff]
  have hout : UV.FermionWick.cycleClass σ.val c.out=c := Quotient.out_eq _
  have hs : c.out∈σ.val.support := Equiv.Perm.mem_support.mpr (σ.property c.out).1
  constructor
  · intro h
    exact (Quotient.sound h.1.symm).trans hout
  · intro h
    exact ⟨Quotient.exact (hout.trans h.symm),hs⟩

/-- The same-cycle quotient is enumerated in its physical successor order. -/
def pairCyclicChart {n : ℕ} (σ : PairPermutation n) (c : PairCycle σ) :
    Fin (σ.val.toList c.out).length ≃ PairCycleVertex σ c :=
  (List.Nodup.getEquiv _ (Equiv.Perm.nodup_toList _ _)).trans
    (Equiv.subtypeEquivRight (cycle_list_mem σ c))

theorem pair_cyclic_chart_apply {n : ℕ} (σ : PairPermutation n) (c : PairCycle σ)
    (i : Fin (σ.val.toList c.out).length) :
    (pairCyclicChart σ c i).val=(σ.val.toList c.out).get i := rfl

theorem pair_cyclic_chart_length {n : ℕ} (σ : PairPermutation n) (c : PairCycle σ) :
    (σ.val.toList c.out).length=Fintype.card (PairCycleVertex σ c) := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (pairCyclicChart σ c)

private theorem fin_rotate_val (n : ℕ) (i : Fin n) :
    (finRotate n i).val=(i.val+1)%n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => simp [finRotate_succ_apply,Fin.val_add,Nat.add_mod_mod]

/-- Rotation of the standard finite cycle is exactly the physical
charged successor, including the closing edge. -/
theorem pair_cyclic_chart_step {n : ℕ} (σ : PairPermutation n) (c : PairCycle σ)
    (i : Fin (σ.val.toList c.out).length) :
    (pairCyclicChart σ c (finRotate _ i)).val=σ.val (pairCyclicChart σ c i).val := by
  rw [pair_cyclic_chart_apply,pair_cyclic_chart_apply]
  have h := Equiv.Perm.next_toList_eq_apply σ.val c.out
    ((σ.val.toList c.out).get i) (List.get_mem ..)
  change (σ.val.toList c.out).next (σ.val.toList c.out)[i.val] _=
    σ.val (σ.val.toList c.out)[i.val] at h
  rw [List.next_getElem _ (Equiv.Perm.nodup_toList _ _)] at h
  simpa only [List.get_eq_getElem,fin_rotate_val] using h

/-- Every cycle used in the Fourier sewing has at least two lines. -/
theorem pair_cyclic_chart_length_two {n : ℕ} (σ : PairPermutation n) (c : PairCycle σ) :
    2≤(σ.val.toList c.out).length := by
  rw [pair_cyclic_chart_length]
  exact pair_cycle_card_two σ c

end UV.ThermalPair.Smeared.Interaction.Cube
