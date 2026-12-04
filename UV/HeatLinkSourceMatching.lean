import UV.HeatLinkSourceTopologies
import UV.HeatLinkSourceProbePairs

/-! A positional Wick matching of all charged marks and all boundary
testers generates the three possible edge types. Its action-action edges
become independent photon lines. An action-test edge carries the opposite
of the fixed test momentum. Pure test-test edges are scalar constants. -/
noncomputable section
open Classical Equiv Finset UV.SectorPlane
namespace UV.HeatLinkMarks.ElectricOrders

variable {A T : Type} [Fintype A] [Fintype T] {e : ℕ} (E : (Fin e×Bool) ≃ A⊕T)

def internalPair (i : Fin e) := ∀ s,(E (i,s)).isLeft=true
abbrev Internal := {i : Fin e // internalPair E i}
abbrev External := {p : Fin e×Bool // (E p).isLeft=true ∧ ¬internalPair E p.1}

private def actionEnds : A ≃ {p : Fin e×Bool // (E p).isLeft=true} where
  toFun a := ⟨E.symm (.inl a),by simp⟩
  invFun p := (E p.val).getLeft p.property
  left_inv a := by simp
  right_inv p := by
    apply Subtype.ext
    apply E.injective
    rw [E.apply_symm_apply]
    exact (Sum.getLeft_eq_iff p.property).mp rfl |>.symm

private def classified : {p : Fin e×Bool // (E p).isLeft=true} ≃ (Internal E×Bool)⊕External E where
  toFun p := if h : internalPair E p.val.1 then .inl (⟨p.val.1,h⟩,p.val.2) else .inr ⟨p.val,p.property,h⟩
  invFun
    | .inl (i,s) => ⟨(i.val,s),i.property s⟩
    | .inr p => ⟨p.val,p.property.1⟩
  left_inv p := by
    by_cases h : internalPair E p.val.1 <;> simp [h]
  right_inv
    | .inl (i,s) => by simp only [dif_pos i.property]
    | .inr p => by simp only [dif_neg p.property.2]

def pairedLabels : A ≃ (Fin (Fintype.card (Internal E))×Bool)⊕Fin (Fintype.card (External E)) :=
  ((actionEnds E).trans (classified E)).trans (((Fintype.equivFin (Internal E)).prodCongr
    (Equiv.refl Bool)).sumCongr (Fintype.equivFin (External E)))

def opposite (p : Fin e×Bool) := (p.1,!p.2)

omit [Fintype A] [Fintype T] in
private theorem external_right (v : External E) : (E (opposite v.val)).isRight=true := by
  by_contra hn
  apply v.property.2
  intro s
  by_cases h : s=v.val.2
  · subst s; exact v.property.1
  · have hs : s= !v.val.2 := by cases hv : v.val.2 <;> cases s <;> simp_all
    rw [hs]
    change (E (opposite v.val)).isLeft=true
    cases eq : E (opposite v.val) <;> simp_all

def boundaryTest (v : External E) : T := (E (opposite v.val)).getRight (external_right E v)

abbrev Slots {k o : ℕ} (length : Fin o→ℕ) (order : NativeVisit k length→ℕ) :=
  (v : NativeVisit k length) × Fin (order v+1)

variable {b : NormalReciprocalBasis} {k o t : ℕ} {length : Fin o→ℕ} {order : NativeVisit k length→ℕ}

/-- The matching comes directly from the Wick polynomial of all the
original Fourier entries and Maxwell tests. -/
def matchingWord {A T : Type} [Fintype A] [Fintype T] {P : List (Fin (Fintype.card (A⊕T))×Fin (Fintype.card (A⊕T)))}
    (hP : P∈UV.CurvatureWick.matchings (Fintype.card (A⊕T)) (List.ofFn (fun i : Fin (Fintype.card (A⊕T)) => i))) :
    (Fin P.length×Bool) ≃ A⊕T :=
  (UV.MarkedRoot.OrderedAction.partnerEquiv P hP).trans (Fintype.equivFin (A⊕T)).symm

def graphOfWord (τ : Perm (Fin k)) {e : ℕ} (E : (Fin e×Bool) ≃ Slots length order⊕Fin t)
    (axis : Slots length order→UnitVector OSFourSpace) (test : Fin t→NormalReciprocalLattice b)
    (src dst : Fin o→NormalReciprocalLattice b) (row col : Fin o→Fin 4) :
    ChordGraph (sourceShape τ (Fintype.card (Internal E)) length order) b (Fintype.card (External E)) where
  labels := (originalSlots τ _ length order).trans (pairedLabels E)
  direction v := axis ((pairedLabels E).symm v)
  probe i := -test (boundaryTest E ((Fintype.equivFin (External E)).symm i))
  source := src
  sink := dst
  row := row
  column := col

omit [Fintype A] [Fintype T] in
/-- Each claimed external transfer really is the negative of the same
boundary test which occurs at the opposite end in this Wick term. -/
theorem external_momentum {M : Type*} [AddCommGroup M] (q : Fin e×Bool→M) (test : T→M)
    (h : ∀ i,q (i,false)= -q (i,true)) (ht : ∀ p j,E p=.inr j → q p=test j) (v : External E) :
    q v.val= -test (boundaryTest E v) := by
  have testEq : E (opposite v.val)=.inr (boundaryTest E v) :=
    (Sum.getRight_eq_iff (external_right E v)).mp rfl
  rw [←ht _ _ testEq]
  rcases v with ⟨⟨i,s⟩,hv⟩
  cases s
  · exact h i
  · simpa only [opposite,Bool.not_true,neg_neg] using (congrArg Neg.neg (h i)).symm

/-- The momentum on every original differentiation slot is recovered after
numbering the pairs. This identifies the transfer delta and the signed chord
phase in each matrix entry of the bordered determinant. -/
def numberedPort {M : Type*} [AddCommGroup M] (q : Fin e×Bool→M) (test : T→M) :
    (Fin (Fintype.card (Internal E))×Bool)⊕Fin (Fintype.card (External E)) → M
  | .inl (i,s) =>
    let j := (Fintype.equivFin (Internal E)).symm i
    if s then q (j.val,true) else -q (j.val,true)
  | .inr i => -test (boundaryTest E ((Fintype.equivFin (External E)).symm i))

omit [Fintype A] [Fintype T] in
theorem contact_momentum {M : Type*} [AddCommGroup M] (q : Fin e×Bool→M) (test : T→M)
    (hq : ∀ i,q (i,false)= -q (i,true)) (ht : ∀ p j,E p=.inr j → q p=test j) (a : A) :
    numberedPort E q test (pairedLabels E a)=q (E.symm (.inl a)) := by
  let w := E.symm (Sum.inl a)
  have hl : (E w).isLeft=true := by simp [w]
  by_cases h : internalPair E w.1
  · change numberedPort E q test (((Fintype.equivFin (Internal E)).prodCongr
      (Equiv.refl Bool) |>.sumCongr (Fintype.equivFin (External E))) (if hi : internalPair E w.1 then
        .inl (⟨w.1,hi⟩,w.2) else .inr ⟨w,hl,hi⟩))=q w
    simp only [dif_pos h,Equiv.sumCongr_apply,Sum.map_inl,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,
      numberedPort,Equiv.symm_apply_apply]
    have signed (v : Fin e×Bool) : (if v.2 then q (v.1,true) else -q (v.1,true))=q v := by
      rcases v with ⟨i,s⟩
      cases s <;> simp [hq]
    exact signed w
  · change numberedPort E q test (((Fintype.equivFin (Internal E)).prodCongr
      (Equiv.refl Bool) |>.sumCongr (Fintype.equivFin (External E))) (if hi : internalPair E w.1 then
        .inl (⟨w.1,hi⟩,w.2) else .inr ⟨w,hl,hi⟩))=q w
    simp only [dif_neg h,Equiv.sumCongr_apply,Sum.map_inr,numberedPort,Equiv.symm_apply_apply]
    exact (external_momentum E q test hq ht ⟨w,hl,h⟩).symm

omit [Fintype A] [Fintype T] in
theorem internal_axis (u : A→UnitVector OSFourSpace) (v : T→UnitVector OSFourSpace)
    (i : Internal E) (s : Bool) :
    u ((pairedLabels E).symm (.inl ((Fintype.equivFin (Internal E)) i,s)))=Sum.elim u v (E (i.val,s)) := by
  change u ((E (↑((Fintype.equivFin (Internal E)).symm ((Fintype.equivFin (Internal E)) i)),s)).getLeft _)=_
  simp only [Equiv.symm_apply_apply]
  have read (z : A⊕T) (h : z.isLeft) : u (z.getLeft h)=Sum.elim u v z := by
    cases z with
    | inl a => rfl
    | inr j => contradiction
  exact read _ (i.property s)

end UV.HeatLinkMarks.ElectricOrders
