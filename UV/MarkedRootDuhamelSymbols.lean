import UV.MarkedRootDuhamelRouting

/-! Exact identification of the vertex product and free heat factors
of a labelled ordered word with the Marks integrand. -/

noncomputable section

open MeasureTheory Set Real UV.SectorPlane
namespace UV.MarkedRoot.OrderedAction

variable {I L : ℕ} {b : NormalReciprocalBasis} {H : Type*} [Fintype H] [DecidableEq H]
variable (W : DuhamelWords I L H)

def DuhamelWords.carrierIndex (A : Probes b (End I H)) (i : Fin L)
    (j : Fin ((W.labels i).length+1)) (k : NormalReciprocalLattice b) : NormalReciprocalLattice b :=
  k - (((W.labels i).take j.val).map (transfer A)).sum

omit [Fintype H] [DecidableEq H] in
theorem DuhamelWords.carrierIndex_next (A : Probes b (End I H)) (i : Fin L)
    (j : Fin (W.labels i).length) (k : NormalReciprocalLattice b) :
    W.carrierIndex A i j.succ k = W.carrierIndex A i j.castSucc k - transfer A ((W.labels i).get j) := by
  unfold DuhamelWords.carrierIndex
  change k - (((W.labels i).take (j.val+1)).map (transfer A)).sum =
    k - (((W.labels i).take j.val).map (transfer A)).sum - transfer A ((W.labels i)[j.val])
  rw [List.take_succ_eq_append_getElem j.isLt, List.map_append, List.sum_append]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  abel

def rootDirection (s : Bool) : ℝ := if s then 1 else -1

private theorem root_direction_holonomy (a : OSFourSpace) (s : Bool) :
    rootDirection s • a = (if s then a else -a) := by cases s <;> simp [rootDirection]

/-- The actual momentum arguments of a linear insertion use the carrier
index after its momentum transfer. A contact uses its two unit directions. -/
def DuhamelWords.strippedVertex (A : Probes b (End I H)) (a : OSFourSpace)
    (i : Fin L) (k : NormalReciprocalLattice b) (j : Fin (W.labels i).length) : ℝ :=
  match (W.labels i).get j with
  | .inl h => linearEntry (W.vector i) (W.slots i j.castSucc) (W.slots i j.succ)
      ((W.carrierIndex A i j.succ k : OSFourSpace) + rootDirection (W.root i) • a)
      (A.mode h : OSFourSpace) (A.axis h)
  | .inr (h,g) => contactEntry (W.slots i j.castSucc) (W.slots i j.succ) (A.axis h) (A.axis g)

private theorem right_label_aux {α β : Type*} (x : α ⊕ β) (h : ¬x.isLeft) : x.isRight := by
  cases x <;> simp_all

private theorem DuhamelWords.shifted_carrier (a : OSFourSpace) (ha : a∉NormalReciprocalLattice b)
    (ext : H → NormalReciprocalLattice b) (hext : H → UnitVector OSFourSpace)
    (p : Fin I → NormalReciprocalLattice b) (u v : Fin I → UnitVector OSFourSpace)
    (i : Fin L) (j : Fin ((W.labels i).length+1)) (k : NormalReciprocalLattice b) :
    let R := W.routing a ha ext u v
    (k:OSFourSpace)+R.holonomy i+R.shift i p j =
      (W.carrierIndex (endpointProbes ext hext p u v) i j k:OSFourSpace) + rootDirection (W.root i) • a := by
  intro R
  rw [add_right_comm, W.routing_shift a ha ext hext p u v i j k, root_direction_holonomy]
  rfl

/-- Splitting exactly into the linear and contact positions gives the
vertex product in the existing checked Marks amplitude. -/
theorem DuhamelWords.marks_vertex_eq (a : OSFourSpace) (ha : a∉NormalReciprocalLattice b)
    (ext : H → NormalReciprocalLattice b) (hext : H → UnitVector OSFourSpace)
    (p : Fin I → NormalReciprocalLattice b) (u v : Fin I → UnitVector OSFourSpace)
    (i : Fin L) (k : NormalReciprocalLattice b) :
    (W.marks a ha ext hext u v).vertex p i k =
      ∏ j, W.strippedVertex (endpointProbes ext hext p u v) a i k j := by
  let A := endpointProbes ext hext p u v
  let M := W.marks a ha ext hext u v
  let R := W.routing a ha ext u v
  let f := W.strippedVertex A a i k
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j : Fin (W.labels i).length => ((W.labels i).get j).isLeft) f]
  unfold Marks.vertex
  congr 1
  · apply Fintype.prod_equiv (Fintype.equivFin (W.LinearIndex i)).symm
    intro h
    let j := (Fintype.equivFin (W.LinearIndex i)).symm h
    let l := (W.labels i).get j.val
    have he : l = Sum.inl (l.getLeft j.property) := (Sum.inl_getLeft l j.property).symm
    change linearEntry (M.vector i) (M.linearSlots i h).1 (M.linearSlots i h).2
      ((k:OSFourSpace)+R.holonomy i+R.shift i p j.val.succ) (M.momentum i h p) (M.linearPolarization i h) = f j.val
    rw [W.shifted_carrier a ha ext hext p u v i j.val.succ k]
    change _ = (match l with
      | .inl h => linearEntry (W.vector i) (W.slots i j.val.castSucc) (W.slots i j.val.succ)
          ((W.carrierIndex A i j.val.succ k:OSFourSpace)+rootDirection (W.root i) • a) (A.mode h:OSFourSpace) (A.axis h)
      | .inr (h,g) => contactEntry (W.slots i j.val.castSucc) (W.slots i j.val.succ) (A.axis h) (A.axis g))
    rw [he]
    rfl
  · apply Fintype.prod_equiv (Fintype.equivFin (W.ContactIndex i)).symm
    intro h
    let j := (Fintype.equivFin (W.ContactIndex i)).symm h
    let l := (W.labels i).get j.val
    have hr := right_label_aux l j.property
    have he : l = Sum.inr (l.getRight hr) := (Sum.inr_getRight l hr).symm
    change contactEntry (M.contactSlots i h).1 (M.contactSlots i h).2
      (M.firstPolarization i h) (M.secondPolarization i h) = f j.val
    change _ = (match l with
      | .inl h => linearEntry (W.vector i) (W.slots i j.val.castSucc) (W.slots i j.val.succ)
          ((W.carrierIndex A i j.val.succ k:OSFourSpace)+rootDirection (W.root i) • a) (A.mode h:OSFourSpace) (A.axis h)
      | .inr (h,g) => contactEntry (W.slots i j.val.castSucc) (W.slots i j.val.succ) (A.axis h) (A.axis g))
    rw [he]
    rfl

/-- The literal signed Hessian vertex at the incoming/outgoing slots of
the ordered word, before sewing its field factors. -/
def DuhamelWords.orderedVertex (A : Probes b (End I H)) (a : OSFourSpace) (r : ℝ)
    (i : Fin L) (k : NormalReciprocalLattice b) (j : Fin (W.labels i).length) : ℝ :=
  vertex A (rootDirection (W.root i) • a) r (rootDirection (W.root i)) (W.vector i)
    (W.carrierIndex A i j.castSucc k, W.slots i j.castSucc) (W.slots i j.succ) ((W.labels i).get j)

def insertionFactor (A : Probes b (End I H)) (r σ : ℝ) : Label (End I H) → ℝ
  | .inl h => -coupling A r σ h
  | .inr (h,g) => -(coupling A r σ h * coupling A r σ g) / 2

omit [Fintype H] [DecidableEq H] in
theorem DuhamelWords.ordered_vertex_factor (A : Probes b (End I H)) (a : OSFourSpace) (r : ℝ)
    (i : Fin L) (k : NormalReciprocalLattice b) (j : Fin (W.labels i).length) :
    W.orderedVertex A a r i k j = insertionFactor A r (rootDirection (W.root i)) ((W.labels i).get j) *
      W.strippedVertex A a i k j := by
  cases h : (W.labels i).get j with
  | inl e =>
    have heq : (W.carrierIndex A i j.succ k:OSFourSpace)+rootDirection (W.root i) • a =
        (W.carrierIndex A i j.castSucc k:OSFourSpace)+rootDirection (W.root i) • a-(A.mode e:OSFourSpace) := by
      rw [W.carrierIndex_next A i j k,h,transfer,Submodule.coe_sub]
      abel
    simp only [DuhamelWords.orderedVertex, DuhamelWords.strippedVertex, h, insertionFactor, vertex, heq]
  | inr e =>
    rcases e with ⟨h₁,h₂⟩
    simp only [DuhamelWords.orderedVertex, DuhamelWords.strippedVertex, h, insertionFactor, vertex]
    ring

def DuhamelWords.heatProduct (A : Probes b (End I H)) (a : OSFourSpace)
    (i : Fin L) (k : NormalReciprocalLattice b) (t : ℝ) (w : Fin ((W.labels i).length+1) → ℝ) :=
  ∏ j, heat (rootDirection (W.root i) • a) (t * w j)
    (W.carrierIndex A i j k, W.slots i j)

theorem DuhamelWords.heat_product_eq (a : OSFourSpace) (ha : a∉NormalReciprocalLattice b)
    (ext : H → NormalReciprocalLattice b) (hext : H → UnitVector OSFourSpace)
    (p : Fin I → NormalReciprocalLattice b) (u v : Fin I → UnitVector OSFourSpace)
    (i : Fin L) (k : NormalReciprocalLattice b) (r t : ℝ)
    (w : Fin ((W.labels i).length+1) → ℝ) :
    let R := W.routing a ha ext u v
    t ^ (W.labels i).length / t ^ 2 * Real.exp (-r ^ 2 / t) *
      W.heatProduct (endpointProbes ext hext p u v) a i k t w =
        wordHeat (R.timePower i) r t (wordEnergy w (R.shift i p) (R.holonomy i) k) := by
  intro R
  have he : W.heatProduct (endpointProbes ext hext p u v) a i k t w =
      Real.exp (-t * wordEnergy w (R.shift i p) (R.holonomy i) k) := by
    unfold DuhamelWords.heatProduct heat
    rw [← Real.exp_sum, wordEnergy]
    simp_rw [← W.shifted_carrier a ha ext hext p u v i _ k]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he, mul_assoc, ← Real.exp_add]
  simp only [wordHeat, sub_eq_add_neg, neg_mul]
  rfl

end UV.MarkedRoot.OrderedAction
