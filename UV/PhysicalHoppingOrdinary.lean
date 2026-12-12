import UV.PhysicalHoppingAssembly
import UV.ContinueOrderedCurrentLiftedLoop

/-! Periodic probes act on lifted displacements. Do not make a horizontal
basepoint subtraction on a nontrivial winding. Evaluate the ordinary
straight-link or signed interval term at every labelled mark instead. -/

noncomputable section
open MeasureTheory Finset
namespace UV.SectorPlane.OrderedTwoBandPath
open HoppingPlacement
variable {M N : ℕ}

def straightPlacement (a : Fin M → Fin N) (mk : Fin M → ElectricMark) :=
  HoppingPlacement.join (List.ofFn (fun i => ordinaryTerm (a i) (mk i)))

theorem lifted_current_expansion (mk : Fin M → ElectricMark) (z : Fin N → OrderedHopStep) :
    (∏ i, liftedCurrent (mk i) z) = ∑ a : Fin M → Fin N, (straightPlacement a mk).eval z := by
  simp only [liftedCurrent,Fintype.prod_sum,straightPlacement,eval_join,List.map_ofFn,List.prod_ofFn,
    Function.comp_def]

theorem straightPlacement_cost (a : Fin M → Fin N) (mk : Fin M → ElectricMark) :
    (straightPlacement a mk).grade = M ∧ ‖(straightPlacement a mk).coefficient‖ = 1 := by
  simp only [straightPlacement,grade_join,coefficient_join,List.map_ofFn,List.sum_ofFn,List.prod_ofFn,
    Function.comp_def,norm_prod,ordinary_grade,ordinary_coefficient,prod_const_one,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one,and_self]

variable {Z : Type*} [MeasurableSpace Z]

private theorem ordinary_borel (a : Fin N) (mk : Z → ElectricMark) (hmk : ElectricMark.borel mk) :
    borelFamily (fun z => ordinaryTerm a (mk z)) := by
  obtain ⟨hν,hp,hle⟩ := hmk
  let ν := fun z => (mk z).frequency
  let p := fun z => (mk z).momentum
  have ht := borel_prefix a.isLt.le (fun _ z => .timeShift (ν z))
    (fun _ => hopping_measurable_time_shift hν)
  have hs := borel_prefix a.isLt.le (fun _ z => .spaceShift (p z))
    (fun _ => hopping_measurable_space_shift hp)
  have hpre := borel_combine _ _ ht hs
  rcases hle with hpol | ⟨e,he,hpol⟩
  · simp only [ordinaryTerm,hpol]
    exact borel_combine _ _ hpre (borel_one _ (fun z => .pulse (ν z))
      (hopping_measurable_pulse (hν.comp measurable_fst) (measurable_fst.comp measurable_snd)))
  · simp only [ordinaryTerm,hpol]
    exact borel_scale _ (borel_combine _ _
      (borel_combine _ _ hpre (borel_one a (fun z => .timeShift (ν z)) (hopping_measurable_time_shift hν)))
      (borel_one a (fun z => .link (e z) (p z)) (hopping_measurable_link he hp))) measurable_const

private theorem list_borel (L : List (Z → HoppingPlacement N)) (h : ∀ A ∈ L, borelFamily A) :
    borelFamily (fun z => HoppingPlacement.join (L.map (· z))) := by
  induction L with
  | nil => exact ⟨measurable_const,fun _ => measurable_const⟩
  | cons A L ih =>
    exact borel_combine _ _ (h A List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem straightPlacement_borel (a : Fin M → Fin N) (mk : Fin M → Z → ElectricMark)
    (hmk : ∀ i, ElectricMark.borel (mk i)) :
    borelFamily (fun z => straightPlacement a (mk · z)) := by
  let f := fun i (z : Z) => ordinaryTerm (a i) (mk i z)
  have h := list_borel (List.ofFn f) (by
    intro A ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact ordinary_borel (a i) (mk i) (hmk i))
  simpa only [straightPlacement,List.map_ofFn,Function.comp_def,f] using h

private def scan (j : Fin N) (u : Fin N × HoppingSlotInsertion) : List ℝ :=
  if u.1=j then match u.2 with
  | .pulse v => [v]
  | _ => []
  else []

private theorem scan_slots (j : Fin N) (L : List (Fin N × HoppingSlotInsertion)) (p : HoppingSlotPair) :
    (hoppingPlacedSlot (atIndex L j) p).1.marks = L.flatMap (scan j) ++ p.1.marks := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rcases x with ⟨i,u⟩
    by_cases h : i=j
    · subst i
      cases u <;> simp only [hoppingPlacedSlot,atIndex,List.filterMap_cons,List.flatMap_cons,scan,
        if_true,List.foldr_cons,HoppingSlotInsertion.apply,List.nil_append,List.cons_append] at * <;> rw [ih]
    · simp only [atIndex,List.filterMap_cons,h,if_false,List.flatMap_cons,scan,List.nil_append] at *
      exact ih

private theorem scan_prefix (j : Fin N) {k : ℕ} (h : k ≤ N) (i : Fin k → HoppingSlotInsertion)
    (hi : ∀ l m, scan j (l,i m) = []) :
    (alongPrefix k h i).insertions.flatMap (scan j) = [] := by
  simp only [alongPrefix,List.flatMap_eq_nil_iff,List.mem_ofFn]
  rintro _ ⟨m,rfl⟩
  exact hi _ m

private theorem scan_ordinary (a j : Fin N) (mk : ElectricMark) :
    (ordinaryTerm a mk).insertions.flatMap (scan j) = if a=j then mk.scalarFrequency.toList else [] := by
  have ht := scan_prefix j a.isLt.le (fun _ => .timeShift mk.frequency) (fun _ _ => by simp [scan])
  have hs := scan_prefix j a.isLt.le (fun _ => .spaceShift mk.momentum) (fun _ _ => by simp [scan])
  rcases mk with ⟨ν,p,_|e⟩ <;> simp only [ordinaryTerm,combine,scale,List.flatMap_append,ht,hs]
  all_goals by_cases h : a=j <;> simp [atSlot,scan,ElectricMark.scalarFrequency,h]

private theorem scan_join (L : List (HoppingPlacement N)) (j : Fin N) :
    (HoppingPlacement.join L).insertions.flatMap (scan j) =
      L.flatMap (fun P => P.insertions.flatMap (scan j)) := by
  induction L with
  | nil => rfl
  | cons P L ih => simp only [HoppingPlacement.join,combine,List.flatMap_append,ih,List.flatMap_cons]

def straightSlot (a : Fin M → Fin N) (mk : Fin M → ElectricMark)
    (s : Bool) (m : ℝ) (j : Fin N) : HoppingSlotPair :=
  hoppingPlacedSlot (atIndex (straightPlacement a mk).insertions j)
    (barePair (orderedHopSignedMass m (orderedHopBand s j)))

theorem straightSlot_scalar_list (a : Fin M → Fin N) (mk : Fin M → ElectricMark)
    (s : Bool) (m : ℝ) (j : Fin N) :
    (straightSlot a mk s m j).1.marks =
      (List.finRange M).flatMap (fun i => if a i=j then (mk i).scalarFrequency.toList else []) := by
  unfold straightSlot
  rw [scan_slots]
  simp only [straightPlacement,scan_join,List.ofFn_eq_map,List.flatMap_map,scan_ordinary,barePair,List.append_nil]

theorem straightPlacement_scalar_list {n : ℕ} (a : Fin M → Fin (n+2)) (mk : Fin M → ElectricMark)
    (s : Fin (n+2) → ℝ) (j : Fin (n+2)) :
    (((straightPlacement a mk).chargedLoop s).time j).marks =
      (List.finRange M).flatMap (fun i => if a i=j then (mk i).scalarFrequency.toList else []) := by
  unfold chargedLoop
  rw [scan_slots]
  simp only [straightPlacement,scan_join,List.ofFn_eq_map,List.flatMap_map,scan_ordinary,barePair,List.append_nil]

variable {V : Type*} {d K : V → ℕ}

def straightBand (a : HoppingFourierPlacements d K) (v : V) (s : Bool) (m : ℝ)
    (mk : Fin (d v) → ElectricMark) : HoppingFourierComponent true (K v) :=
  let L := (straightPlacement (a v) mk).chargedLoop (bandMass (K v) s m)
  ⟨L.time,L.space,0⟩

theorem straightBand_labels (a : HoppingFourierPlacements d K) (s : V → Bool) (m : ℝ)
    (mk : (v : V) → Fin (d v) → ElectricMark) :
    let L := fun v => straightBand a v (s v) m (mk v)
    ∃ R : HoppingComponentMark L ≃ ScalarLabels mk,
      ∀ i, hoppingComponentFrequency L i = (mk (R i).1 (R i).2).frequency := by
  classical
  intro L
  have hc v := hopping_site_multiset_cover (fun i : {i // (mk v i).isScalar} => a v i)
    (fun i => (mk v i).frequency) (fun j => ((L v).time j).marks) (by
      intro j
      have h := combined_charged_scalar_multiset (mk v) (a v) (fun _ => (0,true)) (fun _ => (0,0))
        (bandMass (K v) (s v) m) j
      rw [combined_charged_scalar_list,←straightPlacement_scalar_list _ _ (bandMass (K v) (s v) m)] at h
      exact h)
  choose R hR using hc
  exact ⟨Equiv.sigmaCongrRight R,fun i => hR i.1 i.2⟩

end UV.SectorPlane.OrderedTwoBandPath
