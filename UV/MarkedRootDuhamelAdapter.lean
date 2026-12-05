import UV.MarkedRootDuhamelSource
import UV.MarkedRootOccurrenceSorting

/-! Source-grade transport from a raw nonzero positional Wick term to its
actual independent momentum sewing. Repeated Fourier labels are retained as
separate occurrences. The only deterministic amplitude factors are the
original probe amplitudes, once for each port. -/

noncomputable section
open MeasureTheory Set Real UV.SectorPlane
namespace UV.MarkedRoot.OrderedAction
open scoped Classical

variable {b : NormalReciprocalBasis} {α β : Type*}

def mappedPath {n : ℕ} (f : α → β) (c : RawPath α n) : RawPath β n :=
  fun j => (mapOccurrenceLabel f (c j).1,(c j).2)

private theorem transfer_map (A : Probes b α) (T : Probes b β) (f : α → β)
    (hq : ∀ e, A.mode e = T.mode (f e)) (l : Label α) :
    transfer T (mapOccurrenceLabel f l) = transfer A l := by
  cases l with
  | inl e => simp [mapOccurrenceLabel,transfer,hq]
  | inr e => rcases e with ⟨u,v⟩; simp [mapOccurrenceLabel,transfer,hq]

private theorem raw_state_map {n : ℕ} (A : Probes b α) (T : Probes b β) (f : α → β)
    (hq : ∀ e, A.mode e = T.mode (f e)) (x : Line b) (c : RawPath α n) (j : Fin (n+1)) :
    rawState T x (mappedPath f c) j = rawState A x c j := by
  have hl : rawLabels (mappedPath f c) = (rawLabels c).map (mapOccurrenceLabel f) := by
    simp [rawLabels,mappedPath,List.map_ofFn,Function.comp_def]
  simp only [rawState,hl,←List.map_take,List.map_map,Function.comp_def,transfer_map A T f hq]
  rfl

def portAmplitude (T : Probes b β) (f : α → β) (l : Label α) :=
  ((labelEnds l).map (T.amplitude ∘ f)).prod

private theorem vertex_map (A : Probes b α) (T : Probes b β) (f : α → β)
    (hq : ∀ e, A.mode e = T.mode (f e)) (hu : ∀ e, A.axis e = T.axis (f e))
    (hA : ∀ e, A.amplitude e = 1) (a : OSFourSpace) (r σ : ℝ) (v : Bool)
    (x : Line b) (s : Slot) (l : Label α) :
    vertex T a r σ v x s (mapOccurrenceLabel f l) =
      portAmplitude T f l * vertex A a r σ v x s l := by
  cases l with
  | inl e => simp [mapOccurrenceLabel,vertex,portAmplitude,labelEnds,coupling,hq,hu,hA]; ring
  | inr e =>
    rcases e with ⟨u,w⟩
    simp [mapOccurrenceLabel,vertex,portAmplitude,labelEnds,coupling,hq,hu,hA]; ring

theorem raw_weight_map {n : ℕ} (A : Probes b α) (T : Probes b β) (f : α → β)
    (hq : ∀ e, A.mode e = T.mode (f e)) (hu : ∀ e, A.axis e = T.axis (f e))
    (hA : ∀ e, A.amplitude e = 1) (a : OSFourSpace) (r σ : ℝ) (v : Bool)
    (τ : Fin (n+1) → ℝ) (g : Line b → ℝ) (x : Line b) (c : RawPath α n) :
    rawWeight T a r σ v τ g x (mappedPath f c) =
      (∏ j,portAmplitude T f (c j).1) * rawWeight A a r σ v τ g x c := by
  unfold rawWeight
  simp only [raw_state_map A T f hq,mappedPath,vertex_map A T f hq hu hA]
  simp_rw [mul_left_comm (heat a _ _) (portAmplitude T f _)]
  rw [Finset.prod_mul_distrib]
  ring

variable {L : ℕ} {A B : Type*} (R : RawOccurrenceWord L (A ⊕ B))
variable (P : List (Fin R.internalList.length × Fin R.internalList.length))
  (hP : P ∈ UV.CurvatureWick.matchings R.internalList.length (List.ofFn (fun i : Fin R.internalList.length => i)))

def RawOccurrenceWord.modeAt (T : Probes b (A ⊕ B)) (i : Fin R.internalList.length) :=
  T.mode (R.read (R.internalList.get i))

def RawOccurrenceWord.axisAt (T : Probes b (A ⊕ B)) (i : Fin R.internalList.length) :=
  T.axis (R.read (R.internalList.get i))

def RawOccurrenceWord.wickCovariance (T : Probes b (A ⊕ B)) (i j : Fin R.internalList.length) :=
  if R.modeAt T i = -R.modeAt T j then
    wilsonTransverseEntry (R.axisAt T i) (R.axisAt T j) (R.modeAt T i) / ‖(R.modeAt T i:OSFourSpace)‖^2 else 0

def RawOccurrenceWord.pairMomentum (T : Probes b (A ⊕ B)) (j : Fin P.length) :=
  R.modeAt T (P.get j).1

def RawOccurrenceWord.pairIn (T : Probes b (A ⊕ B)) (j : Fin P.length) :=
  R.axisAt T (P.get j).1

def RawOccurrenceWord.pairOut (T : Probes b (A ⊕ B)) (j : Fin P.length) :=
  R.axisAt T (P.get j).2

def RawOccurrenceWord.externalMomentum (T : Probes b (A ⊕ B)) (h : R.External) := T.mode (R.read h.val)
def RawOccurrenceWord.externalAxis (T : Probes b (A ⊕ B)) (h : R.External) := T.axis (R.read h.val)

theorem RawOccurrenceWord.nonzero_wick_pair_product (T : Probes b (A ⊕ B))
    (hn : UV.CurvatureWick.matchingWeight (R.wickCovariance T) P ≠ 0) :
    UV.CurvatureWick.matchingWeight (R.wickCovariance T) P =
      ∏ j,barePair (R.pairIn P T) (R.pairOut P T) (R.pairMomentum P T) j := by
  unfold UV.CurvatureWick.matchingWeight
  conv_lhs => rw [←List.ofFn_get P,List.map_ofFn,List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Function.comp_apply]
  have he := nonzero_pairs_opposite P (R.modeAt T)
    (fun i j => wilsonTransverseEntry (R.axisAt T i) (R.axisAt T j) (R.modeAt T i) / ‖(R.modeAt T i:OSFourSpace)‖^2) hn _ (P.get_mem j)
  exact if_pos he

/-- At every original occurrence the positive-and-negative routed pair
and the external probe define its actual unit-direction momentum readout. -/
theorem RawOccurrenceWord.nonzero_wick_readout (T : Probes b (A ⊕ B))
    (hn : UV.CurvatureWick.matchingWeight (R.wickCovariance T) P ≠ 0) (e : End P.length R.External) :
    let Q := endpointProbes (R.externalMomentum T) (R.externalAxis T)
      (R.pairMomentum P T) (R.pairIn P T) (R.pairOut P T)
    Q.mode e = T.mode (R.read (R.endEquiv P hP e)) ∧ Q.axis e = T.axis (R.read (R.endEquiv P hP e)) :=
  R.sew_probe_readouts P hP T _ hn e

def RawOccurrenceWord.probeAmplitude (T : Probes b (A ⊕ B)) : ℝ :=
  ∏ i : Fin L, ∏ j : Fin ((R.sew P hP).labels i).length,
    portAmplitude T (R.read ∘ R.endEquiv P hP) (((R.sew P hP).rawPath i) j).1

/-- The raw coefficient represented in the sorted index type, with exactly
the original labels (the order recovery theorem is used below). -/
def RawOccurrenceWord.rawSewnTerm (T : Probes b (A ⊕ B)) (a : OSFourSpace) (r : ℝ)
    (z : Fin L → NormalReciprocalLattice b × ℝ)
    (w : (i : Fin L) → Fin (((R.sew P hP).labels i).length+1) → ℝ) : ℝ :=
  let W := R.sew P hP
  UV.CurvatureWick.matchingWeight (R.wickCovariance T) P *
    ∏ i, rawStatistics (W.vector i) (W.slots i 0) *
      ((z i).2^(W.labels i).length / ((W.labels i).length.factorial:ℝ)) *
      (exp (-r^2/(z i).2)/(2*π*(z i).2^2)) *
      rawWeight T (rootDirection (W.root i) • a) r (rootDirection (W.root i)) (W.vector i)
        (fun j => (z i).2*w i j) (diagonalData ((z i).1,W.slots i 0)) ((z i).1,W.slots i 0)
        (mappedPath (R.read ∘ R.endEquiv P hP) (W.rawPath i))

theorem RawOccurrenceWord.rawSewnTerm_recovery (i : Fin L) :
    rawLabels (mappedPath (R.read ∘ R.endEquiv P hP) ((R.sew P hP).rawPath i)) = R.labels i := by
  rw [show rawLabels (mappedPath (R.read ∘ R.endEquiv P hP) ((R.sew P hP).rawPath i)) =
    ((R.sew P hP).labels i).map (mapOccurrenceLabel (R.read ∘ R.endEquiv P hP)) by
      simp [rawLabels,mappedPath,DuhamelWords.rawPath,Function.comp_def]]
  exact R.sew_recovers_labels P hP i

/-- Nonzero raw Wick summands, with the original uncontracted labels and
amplitudes, are the actual Duhamel sewing term times the constant amplitude
product. This uses the nonzero matching to derive the signed readouts. -/
theorem RawOccurrenceWord.rawSewnTerm_eq (T : Probes b (A ⊕ B))
    (hn : UV.CurvatureWick.matchingWeight (R.wickCovariance T) P ≠ 0)
    (hg : ∀ i, R.vector i=false → R.slots i 0=none)
    (a : OSFourSpace) (r : ℝ) (z : Fin L → NormalReciprocalLattice b × ℝ)
    (w : (i : Fin L) → Fin (((R.sew P hP).labels i).length+1) → ℝ) :
    R.rawSewnTerm P hP T a r z w = R.probeAmplitude P hP T *
      (R.sew P hP).sewnCoefficient a (R.externalMomentum T) (R.externalAxis T)
        (R.pairMomentum P T) (R.pairIn P T) (R.pairOut P T) r z w := by
  let W := R.sew P hP
  let Q := endpointProbes (R.externalMomentum T) (R.externalAxis T)
      (R.pairMomentum P T) (R.pairIn P T) (R.pairOut P T)
  let f := R.read ∘ R.endEquiv P hP
  have hq (e) : Q.mode e = T.mode (f e) := (R.nonzero_wick_readout P hP T hn e).1
  have hu (e) : Q.axis e = T.axis (f e) := (R.nonzero_wick_readout P hP T hn e).2
  have hamp (e) : Q.amplitude e=1 := rfl
  have hghost (i) : W.vector i=false → W.slots i 0=none := hg i
  unfold RawOccurrenceWord.rawSewnTerm RawOccurrenceWord.probeAmplitude DuhamelWords.sewnCoefficient
  dsimp only
  rw [R.nonzero_wick_pair_product P T hn]
  have hf (i : Fin L) :
    rawStatistics (W.vector i) (W.slots i 0) *
      ((z i).2^(W.labels i).length / ((W.labels i).length.factorial:ℝ)) *
      (exp (-r^2/(z i).2)/(2*π*(z i).2^2)) *
      rawWeight T (rootDirection (W.root i) • a) r (rootDirection (W.root i)) (W.vector i)
        (fun j => (z i).2*w i j) (diagonalData ((z i).1,W.slots i 0)) ((z i).1,W.slots i 0) (mappedPath f (W.rawPath i)) =
    (∏ j,portAmplitude T f ((W.rawPath i) j).1) *
      (W.loopConstant i * W.closureWeight Q i (z i).1 * (∏ j,W.orderedVertex Q a r i (z i).1 j) *
        ((((z i).2 ^ (W.labels i).length / (z i).2^2) * exp (-r^2/(z i).2)) *
          W.heatProduct Q a i (z i).1 (z i).2 (w i))) := by
    rw [raw_weight_map Q T f hq hu hamp]
    rw [←W.raw_normal_component_eq Q a r i (z i).1 (z i).2 (w i) (hghost i)]
    ring
  dsimp only [W,Q,f] at hf
  simp_rw [hf,Finset.prod_mul_distrib]
  ring

end UV.MarkedRoot.OrderedAction
