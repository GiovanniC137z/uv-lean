import UV.ContinueOrderedHopSourceExpansion
import UV.ContinueFourierHoppingMarkOrder

/-! Scalar frequencies in the literal combined Fourier insertion word.
Shifts and duration derivatives never change the scalar-mark multiset. -/

noncomputable section
namespace UV.SectorPlane.OrderedTwoBandPath
open HoppingPlacement

private def pulseValue : HoppingSlotInsertion → Option ℝ
  | .pulse v => some v
  | _ => none

private def placementPulses {N : ℕ} (A : HoppingPlacement N) (j : Fin N) :=
  (atIndex A.insertions j).filterMap pulseValue

private theorem collect_slot (l : List HoppingSlotInsertion) (p : HoppingSlotPair) :
    (hoppingPlacedSlot l p).1.marks = l.filterMap pulseValue ++ p.1.marks := by
  induction l with
  | nil => rfl
  | cons i _ ih => cases i <;> simp only [hoppingPlacedSlot,List.foldr_cons,HoppingSlotInsertion.apply,
      List.filterMap_cons,pulseValue,List.cons_append] at * <;> rw [ih]

private theorem collect_combine {N} (A B : HoppingPlacement N) (j : Fin N) :
    placementPulses (A.combine B) j = placementPulses A j ++ placementPulses B j := by
  simp [placementPulses,combine,atIndex]

private theorem collect_scale {N} (A : HoppingPlacement N) (s : ℂ) (j : Fin N) :
    placementPulses (A.scale s) j = placementPulses A j := rfl

private theorem collect_one {N} (a j : Fin N) (i : HoppingSlotInsertion) :
    placementPulses (atSlot a i) j = if a=j then (pulseValue i).toList else [] := by
  by_cases h : a=j
  · subst a; cases i <;> simp [placementPulses,atSlot,atIndex,pulseValue]
  · simp [placementPulses,atSlot,atIndex,h]

private theorem collect_prefix {N k} (j : Fin N) (hk : k≤N) (f : Fin k → HoppingSlotInsertion)
    (h : ∀ i, pulseValue (f i)=none) : placementPulses (alongPrefix k hk f) j=[] := by
  unfold placementPulses alongPrefix atIndex
  rw [List.filterMap_filterMap,List.filterMap_eq_nil_iff]
  simp only [List.mem_ofFn]
  rintro _ ⟨i,rfl⟩
  dsimp only
  split_ifs <;> simp [h]

private theorem collect_time {N k} (j : Fin N) (hk : k≤N) (f : Fin k → ℝ) :
    placementPulses (alongPrefix k hk (fun l => .timeShift (f l))) j=[] :=
  collect_prefix _ _ _ (fun _ => rfl)

private theorem collect_space {N k} (j : Fin N) (hk : k≤N) (f : Fin k → Spatial) :
    placementPulses (alongPrefix k hk (fun l => .spaceShift (f l))) j=[] :=
  collect_prefix _ _ _ (fun _ => rfl)

private theorem collect_difference {N} (a j : Fin N) (i : Fin (a.val+1)) (t : Bool)
    (s θ η μ ν : ℝ) (p : Spatial) (v : UnitVector Spatial) :
    placementPulses (differenceTerm a i t s θ η μ ν p v) j=[] := by
  cases t <;> simp [differenceTerm,interpolatedPhases,interpolatedDerivative,collect_scale,collect_combine,
    collect_one,collect_time,collect_space,pulseValue]

def ElectricMark.scalarFrequency (m : ElectricMark) : Option ℝ :=
  match m.polarization with
  | .density => some m.frequency
  | .spatial _ => none

private theorem collect_placed {N} (m : ElectricMark) (a j : Fin N)
    (c : EndpointChoice a) (r : ℝ × ℝ) :
    placementPulses (m.placedTerm a c r) j = if a=j then m.scalarFrequency.toList else [] := by
  rcases m with ⟨ν,p,_|e⟩ <;> simp only [ElectricMark.placedTerm]
  all_goals split_ifs <;> simp [softScalarTerm,softTransverseTerm,scalarPulseTerm,ordinaryTerm,zeroLinkTerm,
    collect_scale,collect_combine,collect_one,collect_difference,collect_time,collect_space,pulseValue,ElectricMark.scalarFrequency, *]

private theorem collect_join {N} (L : List (HoppingPlacement N)) (j : Fin N) :
    placementPulses (HoppingPlacement.join L) j = L.flatMap (placementPulses · j) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [HoppingPlacement.join,collect_combine,ih,List.flatMap_cons]

/-- At each physical interval the frequencies are precisely the density
labels assigned there, in label order. The statement includes interpolation
boundaries and zero coefficients. -/
theorem combined_charged_scalar_list {n M : ℕ} (m : Fin M → ElectricMark) (a : Fin M → Fin (n+2))
    (c : (i : Fin M) → EndpointChoice (a i)) (r : Fin M → ℝ × ℝ) (sign : Fin (n+2) → ℝ)
    (j : Fin (n+2)) :
    (((combinedTerm m a c r).chargedLoop sign).time j).marks =
      (List.finRange M).flatMap (fun i => if a i=j then (m i).scalarFrequency.toList else []) := by
  unfold HoppingPlacement.chargedLoop
  rw [collect_slot]
  change (placementPulses (combinedTerm m a c r) j ++ []) = _
  simp only [List.append_nil,combinedTerm,collect_join]
  rw [List.ofFn_eq_map]
  simp only [List.flatMap_map,collect_placed]

end UV.SectorPlane.OrderedTwoBandPath
