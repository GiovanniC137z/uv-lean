import UV.MarkedRootDuhamelSymbols

/-! The actual harmonic factors at all labelled insertion positions
become one sewn photon factor per pair and one retained external factor.
No momentum cutoff or independent radial copy is introduced. -/

noncomputable section

open MeasureTheory Set Real UV.SectorPlane
namespace UV.MarkedRoot.OrderedAction

variable {I L : ℕ} {b : NormalReciprocalBasis} {H : Type*} [Fintype H] [DecidableEq H]
variable (W : DuhamelWords I L H)

def DuhamelWords.allEnds : List (End I H) :=
  (List.ofFn W.labels).flatMap (fun l => l.flatMap labelEnds)

private theorem list_flatmap_product {α β : Type*} (l : List α) (g : α → List β) (f : β → ℝ) :
    ((l.flatMap g).map f).prod = (l.map (fun x => ((g x).map f).prod)).prod := by
  induction l with
  | nil => simp
  | cons h l ih => simp [List.flatMap_cons,List.map_append,List.prod_append,ih]

omit [Fintype H] [DecidableEq H] in
private theorem DuhamelWords.ends_product (f : End I H → ℝ) :
    (∏ i, ∏ j : Fin (W.labels i).length, ((labelEnds ((W.labels i).get j)).map f).prod) =
      (W.allEnds.map f).prod := by
  unfold DuhamelWords.allEnds
  rw [list_flatmap_product]
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  apply Finset.prod_congr rfl
  intro i _
  rw [list_flatmap_product, ← List.prod_ofFn]
  change (List.ofFn ((fun x => ((labelEnds x).map f).prod) ∘ (W.labels i).get)).prod = _
  rw [← List.map_ofFn, List.ofFn_get]

def harmonicEnd (A : Probes b (End I H)) (r : ℝ) (e : End I H) : ℝ :=
  exp (-r * ‖(A.mode e:OSFourSpace)‖)

def insertionConstant {α : Type*} (σ : ℝ) : Label α → ℝ
  | .inl _ => -σ
  | .inr _ => -(σ*σ)/2

omit [Fintype H] [DecidableEq H] in
private theorem insertion_factor_harmonic (ext : H → NormalReciprocalLattice b)
    (hext : H → UnitVector OSFourSpace) (p : Fin I → NormalReciprocalLattice b)
    (u v : Fin I → UnitVector OSFourSpace) (r σ : ℝ) (l : Label (End I H)) :
    let A := endpointProbes ext hext p u v
    insertionFactor A r σ l = insertionConstant σ l * ((labelEnds l).map (harmonicEnd A r)).prod := by
  intro A
  cases l with
  | inl h => simp [A,insertionFactor,insertionConstant,labelEnds,coupling,harmonicEnd,endpointProbes]
  | inr hg => rcases hg with ⟨h,g⟩; simp [A,insertionFactor,insertionConstant,labelEnds,coupling,harmonicEnd,endpointProbes]; ring

def barePair (u v : Fin I → UnitVector OSFourSpace) (p : Fin I → NormalReciprocalLattice b) (i : Fin I) : ℝ :=
  wilsonTransverseEntry (u i) (v i) (p i) / ‖(p i:OSFourSpace)‖^2

omit [DecidableEq H] in
/-- The two harmonic factors on each internal edge combine with its
actual transverse covariance. The external factors remain explicit. -/
theorem paired_harmonics_eq (ext : H → NormalReciprocalLattice b)
    (hext : H → UnitVector OSFourSpace) (p : Fin I → NormalReciprocalLattice b)
    (u v : Fin I → UnitVector OSFourSpace) (r : ℝ) :
    let A := endpointProbes ext hext p u v
    (∏ i,barePair u v p i) * (∏ e : End I H, harmonicEnd A r e) =
      (∏ h : H, exp (-r * ‖(ext h:OSFourSpace)‖)) * (∏ i,sewnPhoton r (u i) (v i) (p i)) := by
  intro A
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  have hi : ∀ i : Fin I, barePair u v p i * (∏ s : Bool, harmonicEnd A r (.inr (i,s))) =
      sewnPhoton r (u i) (v i) (p i) := by
    intro i
    rw [Fintype.prod_bool]
    simp only [A,harmonicEnd,endpointProbes,incidence,Submodule.coe_neg,norm_neg,←exp_add,barePair,sewnPhoton, HeatLinkMarks.photon]
    rw [show -r * ‖(p i:OSFourSpace)‖ + -r * ‖(p i:OSFourSpace)‖ = -(2*r*‖(p i:OSFourSpace)‖) by ring]
    ring
  rw [show (∏ h : H, harmonicEnd A r (.inl h)) = (∏ h : H, exp (-r*‖(ext h:OSFourSpace)‖)) from rfl]
  rw [mul_left_comm,←Finset.prod_mul_distrib]
  exact congrArg (_ * ·) (Finset.prod_congr rfl (fun i _ => hi i))

def DuhamelWords.closureWeight (A : Probes b (End I H)) (i : Fin L) (k : NormalReciprocalLattice b) : ℝ :=
  diagonalData (k,W.slots i 0) (W.carrierIndex A i (Fin.last (W.labels i).length) k,W.slots i (Fin.last (W.labels i).length))

def DuhamelWords.loopConstant (i : Fin L) : ℝ :=
  (if W.vector i then 1/2 else -1) / (2*π * ((W.labels i).length.factorial:ℝ))

def DuhamelWords.graphConstant : ℝ :=
  ∏ i, W.loopConstant i * ∏ j : Fin (W.labels i).length,
    insertionConstant (rootDirection (W.root i)) ((W.labels i).get j)

/-- The multiplicative terms not included in Marks, including exact trace
closure, root/ghost signs, normalized simplex mass and external damping. -/
def DuhamelWords.remainingFactor (ext : H → NormalReciprocalLattice b)
    (hext : H → UnitVector OSFourSpace) (p : Fin I → NormalReciprocalLattice b)
    (u v : Fin I → UnitVector OSFourSpace) (r : ℝ)
    (z : Fin L → NormalReciprocalLattice b × ℝ) : ℝ :=
  W.graphConstant * (∏ h, exp (-r*‖(ext h:OSFourSpace)‖)) *
    ∏ i,W.closureWeight (endpointProbes ext hext p u v) i (z i).1

/-- The literal coefficient of a sewn collection of labelled Duhamel
words, expressed in normalized simplex coordinates and independent
photon and circulating charged momenta. -/
def DuhamelWords.sewnCoefficient (a : OSFourSpace) (ext : H → NormalReciprocalLattice b)
    (hext : H → UnitVector OSFourSpace) (p : Fin I → NormalReciprocalLattice b)
    (u v : Fin I → UnitVector OSFourSpace) (r : ℝ)
    (z : Fin L → NormalReciprocalLattice b × ℝ)
    (w : (i : Fin L) → Fin ((W.labels i).length+1) → ℝ) : ℝ :=
  let A := endpointProbes ext hext p u v
  (∏ h,barePair u v p h) *
    ∏ i, W.loopConstant i * W.closureWeight A i (z i).1 *
      (∏ j, W.orderedVertex A a r i (z i).1 j) *
      (((z i).2 ^ (W.labels i).length / (z i).2 ^ 2 * exp (-r ^ 2 / (z i).2)) *
        W.heatProduct A a i (z i).1 (z i).2 (w i))

/-- Complete termwise reduction to the proved absolute Marks envelope.
The permutation premise is exactly that every labelled external or paired
internal occurrence appears once in the actual ordered action. -/
theorem DuhamelWords.sewn_coefficient_eq
    (hall : W.allEnds.Perm ((Finset.univ : Finset (End I H)).toList))
    (a : OSFourSpace) (ha : a∉NormalReciprocalLattice b)
    (ext : H → NormalReciprocalLattice b) (hext : H → UnitVector OSFourSpace)
    (p : Fin I → NormalReciprocalLattice b) (u v : Fin I → UnitVector OSFourSpace) (r : ℝ)
    (z : Fin L → NormalReciprocalLattice b × ℝ)
    (w : (i : Fin L) → Fin ((W.labels i).length+1) → ℝ) :
    W.sewnCoefficient a ext hext p u v r z w =
      W.remainingFactor ext hext p u v r z * (W.marks a ha ext hext u v).amplitude r p z w := by
  let A := endpointProbes ext hext p u v
  let M := W.marks a ha ext hext u v
  let R := W.routing a ha ext u v
  have ht (i : Fin L) := W.heat_product_eq a ha ext hext p u v i (z i).1 r (z i).2 (w i)
  have hv (i : Fin L) := W.marks_vertex_eq a ha ext hext p u v i (z i).1
  have hF (i : Fin L) : (∏ j, W.orderedVertex A a r i (z i).1 j) =
      ((∏ j : Fin (W.labels i).length, insertionConstant (rootDirection (W.root i)) ((W.labels i).get j)) *
        (∏ j : Fin (W.labels i).length, ((labelEnds ((W.labels i).get j)).map (harmonicEnd A r)).prod)) *
          M.vertex p i (z i).1 := by
    have hf (j : Fin (W.labels i).length) : insertionFactor A r (rootDirection (W.root i))
        ((W.labels i).get j) = insertionConstant (rootDirection (W.root i)) ((W.labels i).get j) *
          ((labelEnds ((W.labels i).get j)).map (harmonicEnd A r)).prod :=
      insertion_factor_harmonic ext hext p u v r _ _
    simp_rw [W.ordered_vertex_factor, hf]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hv i]
  have hAll : (∏ i, ∏ j : Fin (W.labels i).length, ((labelEnds ((W.labels i).get j)).map (harmonicEnd A r)).prod) =
      ∏ e : End I H, harmonicEnd A r e := by
    rw [W.ends_product]
    exact ((hall.map (harmonicEnd A r)).prod_eq).trans (by simp)
  unfold DuhamelWords.sewnCoefficient DuhamelWords.remainingFactor Marks.amplitude DuhamelWords.graphConstant
  simp_rw [show ∀ i : Fin L, (∏ j, W.orderedVertex (endpointProbes ext hext p u v) a r i (z i).1 j) = _ from hF,
    show ∀ i : Fin L, (((z i).2^(W.labels i).length/(z i).2^2*exp (-r^2/(z i).2))*
      W.heatProduct (endpointProbes ext hext p u v) a i (z i).1 (z i).2 (w i)) = _ from ht]
  simp only [Finset.prod_mul_distrib]
  rw [hAll]
  rw [show (W.routing a ha ext u v).incoming = u from rfl,
    show (W.routing a ha ext u v).outgoing = v from rfl]
  have hH := paired_harmonics_eq ext hext p u v r
  -- Rearrange the ordinary scalar factors to apply the exact pairing equality.
  convert congrArg (fun x : ℝ => x *
      ((∏ i,W.loopConstant i) * (∏ i,W.closureWeight A i (z i).1) *
        (∏ i,∏ j : Fin (W.labels i).length,insertionConstant (rootDirection (W.root i)) ((W.labels i).get j)) *
        (∏ i,M.vertex p i (z i).1) *
        ∏ i,wordHeat (R.timePower i) r (z i).2 (wordEnergy (w i) (R.shift i p) (R.holonomy i) (z i).1))) hH using 1 <;>
      dsimp only [A,M,R] <;> ring

end UV.MarkedRoot.OrderedAction
