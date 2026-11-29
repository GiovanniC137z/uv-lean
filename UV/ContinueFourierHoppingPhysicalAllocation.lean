import UV.ContinueFourierHoppingPhysicalMarks

/-! The assignment by scalar endpoint labels agrees, with multiplicities,
with the pulses of the actual signed Gaussian-hopping word. -/

noncomputable section
namespace UV.SectorPlane.OrderedTwoBandPath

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

def ElectricMark.isScalar (m : ElectricMark) : Prop := m.polarization = .density

theorem combined_charged_scalar_multiset {n M : ℕ} (m : Fin M → ElectricMark)
    [DecidablePred (fun i => (m i).isScalar)] (a : Fin M → Fin (n+2))
    (c : (i : Fin M) → EndpointChoice (a i)) (r : Fin M → ℝ × ℝ) (sign : Fin (n+2) → ℝ)
    (j : Fin (n+2)) :
    (((combinedTerm m a c r).chargedLoop sign).time j).marks.Perm
      (hoppingSiteList (fun i : {i // (m i).isScalar} => a i) (fun i => (m i).frequency) j) := by
  classical
  apply List.perm_iff_count.mpr
  intro v
  rw [combined_charged_scalar_list,count_concat,←List.ofFn_eq_map,List.sum_ofFn,count_site]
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
