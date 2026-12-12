import UV.PhysicalHoppingGraph
import UV.ContinueOrderedTorusOpenFourier

/-! An open path has one time slot more than spatial hops. Insert all marks
on the same lifted path as for a closed word, evaluating the final spatial
step at zero. A horizontal mark there vanishes identically. -/

noncomputable section
open MeasureTheory Finset
namespace UV.SectorPlane.OrderedTwoBandPath
open HoppingPlacement

variable {M N n : ℕ}

def terminalOpen (a : Fin M → Fin (n+1)) (mk : Fin M → ElectricMark)
    (s : Bool) (m : ℝ) (p : ℝ × Spatial) : HoppingFourierOpen n :=
  let S := straightSlot a mk s m
  ⟨fun j => (S j).1,fun j => (S j.castSucc).2,p⟩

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


theorem terminalOpen_valid (a : Fin M → Fin (n+1)) (mk : Fin M → ElectricMark)
    (s : Bool) {m : ℝ} (hm : 0<m) (p : ℝ × Spatial) {K : ℕ} (hK : M ≤ K) :
    (terminalOpen a mk s m p).valid m K := by
  refine ⟨fun j => ?_,?_⟩
  · simp only [terminalOpen,straightSlot,hopping_placed_mass,barePair,orderedHop_abs_signed_mass hm]
  let S := straightSlot a mk s m
  have hd : (∑ j, (S j).1.degree) + (∑ j, (S j).2.degree) = M := by
    rw [←sum_add_distrib]
    simp only [S,straightSlot,slot_degree]
    change (∑ j, ((atIndex (straightPlacement a mk).insertions j).map HoppingSlotInsertion.grade).sum + 0) = _
    simp only [add_zero,regroup_degree]
    exact (straightPlacement_cost a mk).1
  rw [Fin.sum_univ_castSucc (fun j => (S j).2.degree)] at hd
  change (∑ j, (S j).1.degree) ≤ K ∧ (∑ j : Fin n, (S j.castSucc).2.degree) ≤ K
  omega

private theorem count_as_sum {α : Type*} [DecidableEq α] (v : α) (l : List α) :
    l.count v = (l.map (fun x => if x=v then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : x=v <;> simp [h,ih,Nat.add_comm]

private theorem count_concat {α : Type*} (F : α → List ℝ) (v : ℝ) (l : List α) :
    (l.flatMap F).count v = (l.map (fun x => (F x).count v)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.flatMap_cons,List.count_append,List.map_cons,List.sum_cons,ih]

private theorem count_site {A S : Type*} [Fintype A] [DecidableEq S] (site : A → S) (freq : A → ℝ) (s : S) (v : ℝ) :
    (hoppingSiteList site freq s).count v = ∑ k : {i // site i=s}, if freq k.val=v then 1 else 0 := by
  rw [count_as_sum]
  simp only [hoppingSiteList,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  exact ((Fintype.equivFin {k // site k=s}).symm.sum_comp (fun k => if freq k.val=v then (1:ℕ) else 0))

private theorem sum_guard {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p] (f : A → ℕ) :
    (∑ i, if p i then f i else 0) = ∑ i : {i // p i}, f i.val := by
  classical
  calc
    _ = (∑ i : {i // p i}, if p i.val then f i else 0) +
        ∑ i : {i // ¬p i}, if p i.val then f i else 0 :=
      (Fintype.sum_subtype_add_sum_subtype p (fun i => if p i then f i else 0)).symm
    _ = _ := by
      have h₁ (i : {i // p i}) : (if p i.val then f i else 0) = f i := if_pos i.property
      have h₂ (i : {i // ¬p i}) : (if p i.val then f i else 0) = 0 := if_neg i.property
      simp only [h₁,h₂,Finset.sum_const_zero,Nat.add_zero]


theorem straightSlot_multiset (a : Fin M → Fin N) (m : Fin M → ElectricMark)
    [DecidablePred (fun i => (m i).isScalar)] (s : Bool) (b : ℝ) (j : Fin N) :
    (straightSlot a m s b j).1.marks.Perm
      (hoppingSiteList (fun i : {i // (m i).isScalar} => a i) (fun i => (m i).frequency) j) := by
  classical
  apply List.perm_iff_count.mpr
  intro v
  rw [straightSlot_scalar_list,count_concat,←List.ofFn_eq_map,List.sum_ofFn,count_site]
  let g := fun i : Fin M => if a i=j then (if (m i).frequency=v then 1 else 0 : ℕ) else 0
  calc
    _ = ∑ i, if (m i).isScalar then g i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hp : (m i).isScalar
      · have hx : (m i).scalarFrequency = some (m i).frequency := by
          simp only [ElectricMark.scalarFrequency,show (m i).polarization=.density from hp]
        by_cases h : a i=j <;> simp [g,h,hp,hx,List.count_singleton]
      · have hx : (m i).scalarFrequency=none := by
          unfold ElectricMark.scalarFrequency
          cases h : (m i).polarization
          · exact (hp h).elim
          · rfl
        by_cases h : a i=j <;> simp [g,h,hp,hx]
    _ = ∑ i : {i // (m i).isScalar}, g i.val := sum_guard _ _
    _ = _ := sum_guard (fun i : {i // (m i).isScalar} => a i=j) (fun i => if (m i).frequency=v then 1 else 0)

end UV.SectorPlane.OrderedTwoBandPath
