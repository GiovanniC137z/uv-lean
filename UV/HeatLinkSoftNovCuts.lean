import UV.ContinueNetworkGaussian

/-! The two mixed photon attachments required for a continuum convolution
follow from bridge-freeness of the rooted multigraph, including parallel
edges. Closed components are computed from the actual closed–closed edges. -/

namespace UV.HeatLinkMarks
open Set

variable {n : ℕ} {E : Type*}

/-- Drop the open root and its incident edges. Self-edges do not change
the connected components. Parallel photons retain their distinct labels
in the original endpoint maps. -/
def closedPhotonGraph (src dst : E → Option (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ∃ e, (src e = some i ∧ dst e = some j) ∨ (src e = some j ∧ dst e = some i)
  symm _ _ h := ⟨h.1.symm,by obtain ⟨e,he⟩ := h.2; exact ⟨e,he.symm⟩⟩
  loopless _ := fun h => h.1 rfl

private theorem exists_crossing {J : Type*} (G : SimpleGraph (Option (Fin n)))
    (src dst : J → Option (Fin n)) (hG : G.Connected) (hcov : NetworkOrientationCovers G src dst)
    (P : Option (Fin n) → Prop) (hroot : ¬P none) {a : Fin n} (ha : P (some a)) :
    ∃ e, ¬(P (src e) ↔ P (dst e)) := by
  classical
  by_contra! h
  have hadj {x y} (adj : G.Adj x y) : P x ↔ P y := by
    obtain ⟨e, ⟨hx,hy⟩ | ⟨hy,hx⟩⟩ := hcov x y adj
    · simpa only [hx,hy] using h e
    · simpa only [hx,hy] using (h e).symm
  have hwalk {x y} (w : G.Walk x y) : P x ↔ P y := by
    induction w with
    | nil => rfl
    | cons h w ih => exact (hadj h).trans ih
  obtain ⟨w⟩ := hG none (some a)
  exact hroot ((hwalk w).mpr ha)

/-- A connected closed component of a bridge-free rooted photon graph
has two *distinct* mixed attachments, even if their endpoints agree. -/
theorem closed_component_two_attachments (src dst : E → Option (Fin n))
    (G : SimpleGraph (Option (Fin n))) (hG : G.Connected) (hc : NetworkOrientationCovers G src dst)
    (Gdel : E → SimpleGraph (Option (Fin n))) (hd : ∀ e,(Gdel e).Connected)
    (hdel : ∀ e, NetworkOrientationCovers (Gdel e) (fun j : {i : E // i≠e} => src j) (fun j => dst j))
    (C : (closedPhotonGraph src dst).ConnectedComponent) :
    let mixed := fun e => ∃ i∈C.supp, (src e=none ∧ dst e=some i) ∨ (dst e=none ∧ src e=some i)
    ∃ e f, e≠f ∧ mixed e ∧ mixed f := by
  intro mixed
  let P : Option (Fin n) → Prop
    | none => False
    | some i => i ∈ C.supp
  obtain ⟨a,ha⟩ := C.nonempty_supp
  have mapCross (e : E) (cross : ¬(P (src e) ↔ P (dst e))) : mixed e := by
    cases hs : src e with
    | none =>
      cases ht : dst e with
      | none => simp [hs,ht] at cross
      | some i => exact ⟨i,by simpa [P,hs,ht] using cross,Or.inl ⟨hs,ht⟩⟩
    | some i =>
      cases ht : dst e with
      | none => exact ⟨i,by simpa [P,hs,ht] using cross,Or.inr ⟨ht,hs⟩⟩
      | some j =>
        exfalso
        apply cross
        rw [hs,ht]
        by_cases heq : i=j
        · rw [heq]
        · exact C.mem_supp_congr_adj ⟨heq,e,Or.inl ⟨hs,ht⟩⟩
  obtain ⟨e,he⟩ := exists_crossing G src dst hG hc P id (a:=a) ha
  obtain ⟨f,hf⟩ := exists_crossing (Gdel e) _ _ (hd e) (hdel e) P id (a:=a) ha
  exact ⟨e,f.val,f.property.symm,mapCross e he,mapCross f.val hf⟩

end UV.HeatLinkMarks
