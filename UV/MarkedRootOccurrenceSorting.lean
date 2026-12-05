import UV.MarkedRootDuhamelSewing
import UV.MarkedRootExternalSource
import Mathlib.Data.List.NodupEquivFin

/-! Tag the actual ports of every ordered Hessian letter before Wick
contraction. Fourier probe labels need not be distinct. -/

noncomputable section
open UV.SectorPlane
namespace UV.MarkedRoot.OrderedAction
open scoped Classical

/-- Every raw insertion supplies its linear port or both ordered contact ports. -/
structure RawOccurrenceWord (L : ℕ) (α : Type*) where
  labels : Fin L → List (Label α)
  slots : (i : Fin L) → Fin ((labels i).length+1) → Slot
  root : Fin L → Bool
  vector : Fin L → Bool

variable {L : ℕ} {A B : Type*} (R : RawOccurrenceWord L (A ⊕ B))

abbrev RawOccurrenceWord.J (R : RawOccurrenceWord L (A ⊕ B)) (i : Fin L) := Fin (R.labels i).length
abbrev RawOccurrenceWord.Port (R : RawOccurrenceWord L (A ⊕ B)) (i : Fin L) (j : R.J i) :=
  Fin (labelEnds ((R.labels i).get j)).length
abbrev RawOccurrenceWord.Pos := (i : Fin L) × (j : R.J i) × R.Port i j

def RawOccurrenceWord.read (x : R.Pos) : A ⊕ B :=
  (labelEnds ((R.labels x.1).get x.2.1)).get x.2.2

def RawOccurrenceWord.loopPositions (i : Fin L) : List ((j : R.J i) × R.Port i j) :=
  (List.finRange _).sigma fun _ => List.finRange _

def RawOccurrenceWord.positions : List R.Pos := (List.finRange L).sigma R.loopPositions

theorem RawOccurrenceWord.positions_nodup : R.positions.Nodup :=
  (List.nodup_finRange _).sigma fun _ => (List.nodup_finRange _).sigma fun _ => List.nodup_finRange _

theorem RawOccurrenceWord.positions_all (x : R.Pos) : x ∈ R.positions := by
  rcases x with ⟨i,j,k⟩
  simp [RawOccurrenceWord.positions,RawOccurrenceWord.loopPositions,List.mem_sigma]

abbrev RawOccurrenceWord.External := {x : R.Pos // (R.read x).isLeft}
abbrev RawOccurrenceWord.Internals := {x : R.Pos // ¬ (R.read x).isLeft}

def RawOccurrenceWord.internalList := R.positions.filter (fun x => !(R.read x).isLeft)

private def RawOccurrenceWord.internalEquiv : Fin R.internalList.length ≃ R.Internals :=
  (R.positions_nodup.filter _ |>.getEquiv R.internalList).trans
    (Equiv.subtypeEquivProp (by funext x; apply propext; simp [RawOccurrenceWord.internalList,R.positions_all]))

def RawOccurrenceWord.endEquiv (P : List (Fin R.internalList.length × Fin R.internalList.length))
    (hP : P ∈ UV.CurvatureWick.matchings R.internalList.length (List.ofFn (fun i : Fin R.internalList.length => i))) :
    End P.length R.External ≃ R.Pos :=
  ((Equiv.refl R.External).sumCongr ((partnerEquiv P hP).trans R.internalEquiv)).trans
    (Equiv.sumCompl fun x : R.Pos => (R.read x).isLeft)

private def portLabel {α β : Type*} (a : Label α) (f : Fin (labelEnds a).length → β) : Label β :=
  match a with
  | .inl _ => .inl (f ⟨0, by simp [labelEnds]⟩)
  | .inr (_,_) => .inr (f ⟨0,by simp [labelEnds]⟩,f ⟨1,by simp [labelEnds]⟩)

private theorem portLabel_ends {α β : Type*} (a : Label α) (f : Fin (labelEnds a).length → β) :
    labelEnds (portLabel a f) = List.ofFn f := by
  cases a with
  | inl v => simp [portLabel,labelEnds,List.ofFn_succ]
  | inr v => rcases v with ⟨v,w⟩; simp [portLabel,labelEnds,List.ofFn_succ]

private theorem portLabel_read {α : Type*} (a : Label α) :
    portLabel a (labelEnds a).get = a := by
  cases a with
  | inl v => rfl
  | inr v => rcases v with ⟨v,w⟩; rfl

def mapOccurrenceLabel {α β : Type*} (f : α → β) := Sum.map f (Prod.map f f)

private theorem relabel_portLabel {α β γ : Type*} (a : Label α) (f : Fin (labelEnds a).length → β) (g : β → γ) :
    mapOccurrenceLabel g (portLabel a f) = portLabel a (g ∘ f) := by cases a <;> rfl

def RawOccurrenceWord.decorate {E : Type*} (f : R.Pos → E) (i : Fin L) : List (Label E) :=
  List.ofFn fun j : R.J i => portLabel ((R.labels i).get j) (fun k => f ⟨i,j,k⟩)

private theorem RawOccurrenceWord.decorate_ends {E : Type*} (f : R.Pos → E) (i : Fin L) :
    (R.decorate f i).flatMap labelEnds = (R.loopPositions i).map (fun y => f ⟨i,y⟩) := by
  simp only [RawOccurrenceWord.decorate,List.ofFn_eq_map,List.flatMap_map,Function.comp_def,
    portLabel_ends,RawOccurrenceWord.loopPositions,List.sigma,List.map_flatMap,List.map_map]

variable (P : List (Fin R.internalList.length × Fin R.internalList.length))
  (hP : P ∈ UV.CurvatureWick.matchings R.internalList.length (List.ofFn (fun i : Fin R.internalList.length => i)))

/-- Each original loop retains its slot indices, vector/ghost choice, and
charge sign. A pair gets one lattice index and two distinct signed ends. -/
def RawOccurrenceWord.sew : DuhamelWords P.length L R.External where
  labels := R.decorate (R.endEquiv P hP).symm
  distinct i := by
    rw [R.decorate_ends]
    apply List.Nodup.map
    · exact (R.endEquiv P hP).symm.injective.comp (fun _ _ h => by cases h; rfl)
    · exact (List.nodup_finRange _).sigma fun _ => List.nodup_finRange _
  slots i j := R.slots i ⟨j.val,by simpa [RawOccurrenceWord.decorate] using j.isLt⟩
  root := R.root
  vector := R.vector

theorem RawOccurrenceWord.sew_allEnds :
    (R.sew P hP).allEnds.Perm ((Finset.univ : Finset (End P.length R.External)).toList) := by
  classical
  have eqn : (R.sew P hP).allEnds = R.positions.map (R.endEquiv P hP).symm := by
    simp only [DuhamelWords.allEnds,RawOccurrenceWord.sew,List.ofFn_eq_map,List.flatMap_map,Function.comp_def,
      RawOccurrenceWord.decorate_ends,RawOccurrenceWord.positions,List.sigma,List.map_flatMap,List.map_map]
  rw [eqn]
  apply (List.perm_ext_iff_of_nodup (R.positions_nodup.map (R.endEquiv P hP).symm.injective) Finset.univ.nodup_toList).mpr
  intro x
  simp only [Finset.mem_toList,Finset.mem_univ,iff_true,List.mem_map]
  exact ⟨(R.endEquiv P hP) x,R.positions_all _,(R.endEquiv P hP).symm_apply_apply _⟩

/-- Forgetting the occurrence tags after routing recovers every raw linear
or quadratic letter at its original index, including coincident probe values. -/
theorem RawOccurrenceWord.sew_recovers_labels (i : Fin L) :
    ((R.sew P hP).labels i).map (mapOccurrenceLabel (R.read ∘ R.endEquiv P hP)) = R.labels i := by
  change (R.decorate _ i).map _ = _
  rw [RawOccurrenceWord.decorate,List.map_ofFn]
  conv_rhs => rw [←List.ofFn_get (R.labels i)]
  congr 1
  funext j
  simp only [Function.comp_apply,relabel_portLabel]
  change portLabel _ (fun k => R.read ((R.endEquiv P hP) ((R.endEquiv P hP).symm ⟨i,j,k⟩))) = _
  simp only [Equiv.apply_symm_apply]
  exact portLabel_read _

theorem RawOccurrenceWord.sew_pair_positions (j : Fin P.length) :
    R.endEquiv P hP (.inr (j,true)) = R.internalList.get (P.get j).1 ∧
    R.endEquiv P hP (.inr (j,false)) = R.internalList.get (P.get j).2 := ⟨rfl,rfl⟩

/-- The actual nonzero Wick weight forces the two readouts at every numbered
internal line to have opposite momenta. -/
theorem RawOccurrenceWord.sew_pair_modes {b : NormalReciprocalBasis} (q : A ⊕ B → NormalReciprocalLattice b)
    (D : Fin R.internalList.length → Fin R.internalList.length → ℝ)
    (hn : UV.CurvatureWick.matchingWeight (fun i j =>
      if q (R.read (R.internalList.get i)) = -q (R.read (R.internalList.get j)) then D i j else 0) P ≠ 0)
    (j : Fin P.length) :
    q (R.read (R.endEquiv P hP (.inr (j,true)))) = -q (R.read (R.endEquiv P hP (.inr (j,false)))) :=
  nonzero_pairs_opposite P (fun i => q (R.read (R.internalList.get i))) D hn _ (P.get_mem j)

/-- The routed positive/negative momenta and both unit polarizations are
exactly those read from the labelled source, including fixed external ports. -/
theorem RawOccurrenceWord.sew_probe_readouts {b : NormalReciprocalBasis} (T : Probes b (A ⊕ B))
    (D : Fin R.internalList.length → Fin R.internalList.length → ℝ)
    (hn : UV.CurvatureWick.matchingWeight (fun i j =>
      if T.mode (R.read (R.internalList.get i)) = -T.mode (R.read (R.internalList.get j)) then D i j else 0) P ≠ 0)
    (e : End P.length R.External) :
    let Q := endpointProbes (fun h : R.External => T.mode (R.read h.val)) (fun h => T.axis (R.read h.val))
      (fun j => T.mode (R.read (R.internalList.get (P.get j).1)))
      (fun j => T.axis (R.read (R.internalList.get (P.get j).1)))
      (fun j => T.axis (R.read (R.internalList.get (P.get j).2)))
    Q.mode e = T.mode (R.read (R.endEquiv P hP e)) ∧ Q.axis e = T.axis (R.read (R.endEquiv P hP e)) := by
  cases e with
  | inl h => exact ⟨rfl,rfl⟩
  | inr js =>
    rcases js with ⟨j,s⟩
    cases s with
    | true => exact ⟨rfl,rfl⟩
    | false =>
      refine ⟨?_,rfl⟩
      have he := R.sew_pair_modes P hP T.mode D hn j
      simpa only [neg_neg] using congrArg Neg.neg he

/-- Raw endpoint order used by the Fourier/Wick polynomial. -/
def RawOccurrenceWord.rawEnds := (List.ofFn R.labels).flatMap (fun l => l.flatMap labelEnds)

theorem RawOccurrenceWord.read_positions : R.positions.map R.read = R.rawEnds := by
  have head (i : Fin L) : R.decorate R.read i = R.labels i := by
    unfold RawOccurrenceWord.decorate
    conv_rhs => rw [←List.ofFn_get (R.labels i)]
    congr 1
    funext j
    exact portLabel_read _
  have h (i : Fin L) := R.decorate_ends R.read i
  simp_rw [head] at h
  simp only [RawOccurrenceWord.positions,List.sigma,List.map_flatMap,List.map_map,Function.comp_def,
    RawOccurrenceWord.rawEnds,List.ofFn_eq_map,List.flatMap_map]
  exact congrArg ((List.finRange L).flatMap ·) (funext fun i => (h i).symm)

def RawOccurrenceWord.internalMode (j : Fin R.internalList.length) : B :=
  let x := R.internalList.get j
  (R.read x).getRight (by
    have hx := List.mem_filter.mp (R.internalList.get_mem j)
    simpa [x] using hx.2)

theorem RawOccurrenceWord.internalMode_order :
    List.ofFn R.internalMode = R.rawEnds.filterMap Sum.getRight? := by
  have hr (l : List (A ⊕ B)) : (l.filterMap Sum.getRight?).map (Sum.inr : B → A ⊕ B) = l.filter Sum.isRight := by
    induction l with
    | nil => rfl
    | cons a l ih => cases a <;> simp [Sum.getRight?,ih]
  apply List.map_injective_iff.mpr Sum.inr_injective
  rw [hr,←R.read_positions,List.filter_map,List.map_ofFn]
  have h (j : Fin R.internalList.length) :
      (Sum.inr (R.internalMode j) : A ⊕ B) = R.read (R.internalList.get j) := Sum.inr_getRight _ _
  simp only [Function.comp_def,h]
  rw [List.ofFn_comp' R.internalList.get R.read,List.ofFn_get]
  simp [RawOccurrenceWord.internalList]

/-- The same Wick sum that occurs in the sourced Fourier polynomial, now
indexed by actual ordered occurrence matchings. No symmetry or factorial
factor is introduced when several probes share a Fourier mode. -/
theorem RawOccurrenceWord.positional_wick_sum (K : B → B → ℝ) :
    pairingSum K (R.rawEnds.filterMap Sum.getRight?) =
      ((UV.CurvatureWick.matchings R.internalList.length (List.ofFn (fun j : Fin R.internalList.length => j))).map
        (UV.CurvatureWick.matchingWeight (fun i j => K (R.internalMode i) (R.internalMode j)))).sum := by
  let N := R.internalList.length
  let l := List.ofFn (fun j : Fin N => j)
  have h₁ := UV.CurvatureWick.wick_sum_over_matchings K id N (List.ofFn R.internalMode)
  have h₂ := UV.CurvatureWick.wick_sum_over_matchings K R.internalMode N l
  rw [←R.internalMode_order]
  unfold pairingSum
  simp only [List.map_id_fun,id_eq,List.length_ofFn] at h₁ ⊢
  simp only [l,List.map_ofFn,Function.comp_def] at h₂
  exact h₁.symm.trans h₂

end UV.MarkedRoot.OrderedAction
