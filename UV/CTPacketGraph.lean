import UV.CTPacketInput

/-! Contract charged components to the vertices of a finite oriented
multigraph. Choose any marked vertex as the grounded one. An unmarked
cut must not have a single boundary edge. This is precisely the
source-free bridge exclusion. Parallel edges and loops are allowed. -/

noncomputable section
open Set Submodule UV.CommonSink

namespace UV.SectorPlane

variable {E : Type} {n : ℕ}

def ctSide (U : Finset (Fin n)) (x : Option (Fin n)) := ∃ i ∈ U, x = some i

def ctCrosses (U : Finset (Fin n)) (x y : Option (Fin n)) : Prop :=
  ¬(ctSide U x ↔ ctSide U y)

structure CTPacketGraph (E : Type) (n : ℕ) where
  src : E → Option (Fin n)
  dst : E → Option (Fin n)
  openEnd : Option (Fin n) → Bool
  marked : Finset (Fin n)
  hopen : ∀ i, openEnd (some i) = true → i ∈ marked
  noBridge : ∀ U : Finset (Fin n), Disjoint U marked → ∀ j,
    ctCrosses U (src j) (dst j) → ∃ i, i ≠ j ∧ ctCrosses U (src i) (dst i)

def ctVertexAxis (i : Option (Fin n)) : Fin n → ℝ := fun k => if i = some k then 1 else 0

@[simp] theorem ct_axis_none : ctVertexAxis (n := n) none = 0 := by
  ext
  simp [ctVertexAxis]

namespace CTPacketGraph

variable (G : CTPacketGraph E n)

abbrev Row := CommonSink.Row G.src G.dst

theorem row (e : E) : G.Row e = ctVertexAxis (G.dst e) - ctVertexAxis (G.src e) := rfl

def Nonexceptional (b : Fin n → OSFourSpace) :=
  (∀ j, j ∉ G.marked → b j = 0) ∧
    ∀ U : Finset (Fin n), ¬Disjoint U G.marked →
      (∑ j ∈ U, (orderedPhotonChart (b j)).2) ≠ 0

def Good (S : Set E) : Prop :=
  (∀ e, G.openEnd (G.src e) = false → G.openEnd (G.dst e) = false → e ∈ S) ∧
    ∀ i ∈ G.marked, ctVertexAxis (some i) ∈ span ℝ (G.Row '' S)

theorem Good.open_axis {G : CTPacketGraph E n} {S : Set E} (hs : G.Good S)
    (i : Option (Fin n)) (hi : G.openEnd i = true) :
    ctVertexAxis i ∈ span ℝ (G.Row '' S) := by
  cases i with
  | none => rw [ct_axis_none]; exact zero_mem _
  | some i => exact hs.2 i (G.hopen i hi)

variable [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
theorem span_row (R : WilsonIncidenceBasis G.Row) : span ℝ (range G.Row) = ⊤ := by
  apply top_unique
  rw [←R.basis.span_eq]
  apply span_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨j,(R.edge_eq j).symm⟩

theorem extend_safe (L S A : Set E) (hl : LinearIndepOn ℝ G.Row L) (hs : L ⊆ S)
    (ha : S ⊆ A) (ht : span ℝ (G.Row '' A) = ⊤) :
    ∃ B : WilsonIncidenceBasis G.Row, L ⊆ (B.tree : Set E) ∧ (B.tree : Set E) ⊆ A ∧
      ∀ j : B.tree, j.val ∉ S → span ℝ (G.Row '' S) ≤ LinearMap.ker (B.basis.coord j) := by
  classical
  obtain ⟨I,hI,hLI,hspan,hli⟩ := exists_linearIndepOn_extension hl hs
  obtain ⟨J,hJA,hIJ,hfull,hj⟩ := exists_linearIndepOn_extension hli (hI.trans ha)
  let T := J.toFinset
  have he : (T : Set E) = J := Set.coe_toFinset _
  have hr : range (fun j : T => G.Row j) = G.Row '' J := by rw [←he,image_eq_range]; rfl
  have hi : LinearIndependent ℝ (fun j : T => G.Row j) := by
    change LinearIndepOn ℝ G.Row (T : Set E)
    rwa [he]
  have hs : ⊤ ≤ span ℝ (range (fun j : T => G.Row j)) := by
    rw [hr,←ht]
    exact span_le.mpr hfull
  let B : WilsonIncidenceBasis G.Row := ⟨T,Module.Basis.mk hi hs,Module.Basis.mk_apply _ _⟩
  refine ⟨B,he.symm ▸ hLI.trans hIJ,he.symm ▸ hJA,fun j hj => span_le.mpr ?_⟩
  intro x hx
  have hk : span ℝ (G.Row '' I) ≤ LinearMap.ker (B.basis.coord j) := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have hit : i ∈ B.tree := by change i ∈ (T : Set E); rw [he]; exact hIJ hi
    let a : B.tree := ⟨i,hit⟩
    change B.basis.repr (G.Row a) j = 0
    have hne : a ≠ j := by
      intro h
      apply hj
      rw [←h]
      exact hI hi
    rw [←B.edge_eq,B.basis.repr_self_apply,if_neg hne]
  exact hk (hspan hx)

end CTPacketGraph
end UV.SectorPlane
