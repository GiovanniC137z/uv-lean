import UV.ContinueOrderedHopEndpointRouting
import UV.ContinueFourierHoppingLoop

/-! The actual source placement terms have bounded coefficients and insert at
most two derivatives per endpoint, uniformly in the number of unmarked hops. -/

noncomputable section
open MeasureTheory Finset Set
open scoped RealInnerProductSpace

namespace UV.SectorPlane.HoppingPlacement

def grade {N : ℕ} (A : HoppingPlacement N) := (A.insertions.map fun e => e.2.grade).sum

theorem grade_combine {N : ℕ} (A B : HoppingPlacement N) : (A.combine B).grade = A.grade+B.grade := by
  simp [grade,combine]

theorem grade_scale {N : ℕ} (A : HoppingPlacement N) (c : ℂ) : (A.scale c).grade = A.grade := rfl

theorem grade_slot {N : ℕ} (j : Fin N) (i : HoppingSlotInsertion) : (atSlot j i).grade = i.grade := by
  simp [grade,atSlot]

theorem grade_prefix {N n : ℕ} (h : n ≤ N) (i : Fin n → HoppingSlotInsertion) :
    (alongPrefix n h i).grade = ∑ j, (i j).grade := by
  simp [grade,alongPrefix,List.sum_ofFn]

private theorem single_degree (i : HoppingSlotInsertion) (S : HoppingSlotPair) :
    (i.apply S).1.degree + (i.apply S).2.degree = i.grade+(S.1.degree+S.2.degree) := by
  cases i <;> simp [HoppingSlotInsertion.apply,HoppingSlotInsertion.grade,
    HoppingCarrierSlot.degree,HoppingSpatialSlot.withMark] <;> omega

private theorem slot_degree (L : List HoppingSlotInsertion) (S : HoppingSlotPair) :
    (hoppingPlacedSlot L S).1.degree + (hoppingPlacedSlot L S).2.degree =
      (L.map HoppingSlotInsertion.grade).sum+(S.1.degree+S.2.degree) := by
  induction L with
  | nil => simp [hoppingPlacedSlot]
  | cons i L ih =>
    change (i.apply (hoppingPlacedSlot L S)).1.degree + (i.apply (hoppingPlacedSlot L S)).2.degree = _
    rw [single_degree,ih,List.map_cons,List.sum_cons,add_assoc]

private theorem regroup_degree {N : ℕ} (L : List (Fin N × HoppingSlotInsertion)) :
    (∑ j, ((atIndex L j).map HoppingSlotInsertion.grade).sum) = (L.map fun e => e.2.grade).sum := by
  induction L with
  | nil => simp [atIndex]
  | cons e L ih =>
    have he (j : Fin N) : ((atIndex (e::L) j).map HoppingSlotInsertion.grade).sum =
        (if j=e.1 then e.2.grade else 0)+((atIndex L j).map HoppingSlotInsertion.grade).sum := by
      by_cases hj : j=e.1
      · subst j; simp [atIndex]
      · simp [atIndex,hj,Ne.symm hj]
    simp_rw [he]
    rw [sum_add_distrib,ih]
    simp

def barePair (s : ℝ) : HoppingSlotPair :=
  (⟨s,0,[],0⟩,⟨0,Fin.elim0,0,Fin.elim0⟩)

def chargedLoop {n : ℕ} (A : HoppingPlacement (n+2)) (sign : Fin (n+2) → ℝ) : HoppingFourierLoop n :=
  let t := fun j => hoppingPlacedSlot (atIndex A.insertions j) (barePair (sign j))
  ⟨fun j => (t j).1, fun j => (t j).2⟩

theorem chargedLoop_valid {n M : ℕ} (A : HoppingPlacement (n+2)) {m : ℝ}
    {sign : Fin (n+2) → ℝ} (hSign : ∀ j, |sign j|=m) (hM : A.grade ≤ M) :
    (A.chargedLoop sign).valid m M := by
  refine ⟨fun j => by simpa only [chargedLoop,hopping_placed_mass,barePair] using hSign j,?_⟩
  have hs : ∑ j, ((A.chargedLoop sign).time j).degree + ∑ j, ((A.chargedLoop sign).space j).degree = A.grade := by
    rw [←sum_add_distrib]
    change (∑ j, ((hoppingPlacedSlot (atIndex A.insertions j) (barePair (sign j))).1.degree +
      (hoppingPlacedSlot (atIndex A.insertions j) (barePair (sign j))).2.degree)) = _
    simp_rw [slot_degree]
    change (∑ j, ((atIndex A.insertions j).map HoppingSlotInsertion.grade).sum + 0) = _
    simp only [add_zero,regroup_degree,grade]
  omega

/-- Every concrete placement of bounded grade yields a genuinely integrable
closed charged word and the stated uniform in hop-count normalization. -/
theorem charged_cost {n M : ℕ} (A : HoppingPlacement (n+2)) {m σ : ℝ} (hm : 0<m) (hσ : 0<σ)
    (g : ℝ) {sign : Fin (n+2) → ℝ} (hs : ∀ j, |sign j|=m) (hM : A.grade ≤ M) :
    Integrable ((A.chargedLoop sign).word g σ) ∧
    (∫ x, ‖(A.chargedLoop sign).word g σ x‖) ≤
      (hoppingFourierBudget m g hσ M * (|g|/m)^n)*(A.chargedLoop sign).weight :=
  (A.chargedLoop sign).absolute_cost hm hσ g (A.chargedLoop_valid hs hM)


def join {N : ℕ} : List (HoppingPlacement N) → HoppingPlacement N
  | [] => ⟨1,[]⟩
  | a :: L => a.combine (join L)

theorem eval_join {N : ℕ} (L : List (HoppingPlacement N)) (z : Fin N → OrderedHopStep) :
    (join L).eval z = (L.map (fun a => a.eval z)).prod := by
  induction L with
  | nil => simp [join,eval]
  | cons a L ih => simp only [join,eval_combine,ih,List.map_cons,List.prod_cons]

theorem grade_join {N : ℕ} (L : List (HoppingPlacement N)) :
    (join L).grade = (L.map grade).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [join,grade_combine,ih,List.map_cons,List.sum_cons]

theorem coefficient_join {N : ℕ} (L : List (HoppingPlacement N)) :
    (join L).coefficient = (L.map HoppingPlacement.coefficient).prod := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [join,combine,ih,List.map_cons,List.prod_cons]

end UV.SectorPlane.HoppingPlacement
