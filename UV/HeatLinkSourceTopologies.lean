import UV.HeatLinkSourceElimination
import UV.HeatLinkSourceMatrix

/-! The closed permutation and the open paths in a bordered determinant
generate a Shape. Positive valences come from the Taylor order at each
visit. The construction also retains singleton cycles and empty paths. -/
noncomputable section
open Classical Equiv Finset UV.SectorPlane
namespace UV.HeatLinkMarks.ElectricOrders
open UV.WilsonCharge.ClosedVisitPermutation

variable {k o : ℕ} (τ : Perm (Fin k))

abbrev RingIndex := ((j : Fin 4) × Fixed τ (fun _ => 0) j) ⊕ LongOrbit τ

def tailCount : RingIndex τ → ℕ
  | .inl _ => 0
  | .inr c => (word τ c).length-1

private theorem long_count (c : LongOrbit τ) : tailCount τ (.inr c)+1=(word τ c).length := by
  have := word_length τ c
  change (word τ c).length-1+1=_
  omega

def slotEquiv : ((c : RingIndex τ)×Fin (tailCount τ c+1)) ≃ Fin k := by
  let pack : ((c : RingIndex τ)×Fin (tailCount τ c+1)) ≃
      ((j : Fin 4) × Fixed τ (fun _ => 0) j) ⊕ ((c : LongOrbit τ)×Fin (word τ c).length) :=
    { toFun := fun a => match a with
        | ⟨.inl v,_⟩ => .inl v
        | ⟨.inr c,i⟩ => .inr ⟨c,Fin.cast (long_count τ c) i⟩
      invFun := fun a => match a with
        | .inl v => ⟨.inl v,0⟩
        | .inr ⟨c,j⟩ => ⟨.inr c,Fin.cast (long_count τ c).symm j⟩
      left_inv := by
        rintro ⟨v,j⟩
        cases v with
        | inl v =>
          have hj : j=0 := Subsingleton.elim (α:=Fin 1) _ _
          subst j
          rfl
        | inr c => rfl
      right_inv := by rintro (v|⟨c,j⟩) <;> rfl }
  exact pack.trans (equiv τ (fun _ => 0))

theorem slot_next (c : RingIndex τ) (j : Fin (tailCount τ c+1)) :
    slotEquiv τ ⟨c,j+1⟩=τ (slotEquiv τ ⟨c,j⟩) := by
  rcases c with ⟨v,f⟩|c
  · exact f.property.1.symm
  · let i := Fin.cast (long_count τ c) j
    have eq : Fin.cast (long_count τ c) (j+1)=nextIndex τ c i := by
      apply Fin.ext
      have h := word_length τ c
      have h1 : 1<tailCount τ (.inr c)+1 := by rw [long_count]; omega
      have one : ((1 : Fin (tailCount τ (.inr c)+1)):ℕ)=1 := Nat.mod_eq_of_lt h1
      change (j+1).val=(j.val+1)%(word τ c).length
      rw [Fin.val_add,one]
      exact congrArg ((j.val+1)%·) (long_count τ c)
    change atVisit τ c (Fin.cast (long_count τ c) (j+1))=τ (atVisit τ c i)
    rw [eq,atVisit_next]

def ringAt := (Fintype.equivFin (RingIndex τ)).symm

abbrev NativeVisit (k : ℕ) {o : ℕ} (length : Fin o→ℕ) := Fin k ⊕ ((i : Fin o)×Fin (length i))

def sourceShape (photons : ℕ) (length : Fin o→ℕ) (order : NativeVisit k length→ℕ) : Shape where
  photons := photons
  cycles := Fintype.card (RingIndex τ)
  openLines := o
  cycleLength c := tailCount τ (ringAt τ c)
  openLength := length
  anchorOrder c := order (.inl (slotEquiv τ ⟨ringAt τ c,0⟩))
  cycleOrder c j := order (.inl (slotEquiv τ ⟨ringAt τ c,j.succ⟩))
  openOrder i j := order (.inr ⟨i,j⟩)

variable (photons : ℕ) (length : Fin o→ℕ) (order : NativeVisit k length→ℕ)

def visitIndex : Visit (sourceShape τ photons length order) ≃ NativeVisit k length :=
  ((Equiv.sigmaCongrLeft (β:=fun c => Fin (tailCount τ c+1)) (ringAt τ)).trans
    (slotEquiv τ)).sumCongr (Equiv.refl _)

private theorem order_read (v : Visit (sourceShape τ photons length order)) :
    v.order=order (visitIndex τ photons length order v) := by
  rcases v with ⟨c,j⟩|⟨i,j⟩
  · refine Fin.cases ?_ (fun a => ?_) j <;> rfl
  · rfl

/-- Every labelled differentiation slot of the original matrix entries
occurs once in the generated graph, with its original valence. -/
def originalSlots : Occurrence (sourceShape τ photons length order) ≃
    ((v : NativeVisit k length) × Fin (order v+1)) :=
  (Equiv.sigmaCongrRight (fun v => finCongr (congrArg (·+1) (order_read τ photons length order v)))).trans
    (Equiv.sigmaCongrLeft (β:=fun v => Fin (order v+1)) (visitIndex τ photons length order))

/-- Charged determinant products with their row/column orientation are
the products along the cycles of the inverse permutation. -/
theorem closed_source_word (A : Fin k→Fin k→ℂ) :
    (∏ i,A (τ i) i)=∏ c : RingIndex τ⁻¹, ∏ j : Fin (tailCount τ⁻¹ c+1),
      A (slotEquiv τ⁻¹ ⟨c,j⟩) (slotEquiv τ⁻¹ ⟨c,j+1⟩) := by
  simp_rw [slot_next]
  have H := (slotEquiv τ⁻¹).prod_comp (fun i => A i (τ⁻¹ i))
  rw [Fintype.prod_sigma] at H
  exact (by simpa only [Perm.inv_apply_self] using Equiv.prod_comp τ (fun i => A i (τ⁻¹ i)) : (∏ i,A (τ i) i)=∏ i,A i (τ⁻¹ i)).trans H.symm

end UV.HeatLinkMarks.ElectricOrders
