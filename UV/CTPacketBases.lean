import UV.CTPacketGraph

/-! Two spanning-tree estimates for the same momentum integral.
All constrained soft ends that are open in the first routing can
be left free in the other one. The cut proof uses the grounded
incidence rows, so does not require simple graphs. -/

noncomputable section
open Set Submodule MeasureTheory UV.CommonSink
open scoped Topology

namespace UV.SectorPlane
namespace CTPacketGraph
variable {E : Type} {n : ℕ} (G : CTPacketGraph E n)


def Adapted (B : WilsonIncidenceBasis G.Row) (S : Set E) :=
  ∀ j : B.tree, j.val ∉ S → span ℝ (G.Row '' S) ≤ LinearMap.ker (B.basis.coord j)

variable {G} {S : Set E} {B : WilsonIncidenceBasis G.Row}

theorem Adapted.mixed (h : G.Adapted B S) (hs : G.Good S) {j : E} (hj : j ∉ S) (hb : j ∈ B.tree) :
    G.openEnd (G.src j) = false ∨ G.openEnd (G.dst j) = false := by
  classical
  by_contra! hn
  let J : B.tree := ⟨j,hb⟩
  have hz : B.basis.repr (G.Row J) J = 0 :=
    h J hj (by
      rw [G.row]
      exact Submodule.sub_mem _
        (hs.open_axis _ (Bool.eq_true_of_not_eq_false hn.2))
        (hs.open_axis _ (Bool.eq_true_of_not_eq_false hn.1)))
  rw [←B.edge_eq,B.basis.repr_self_apply,if_pos rfl] at hz
  exact one_ne_zero hz

private theorem open_incident (hs : G.Good S) {j : E} (hj : j ∉ S) :
    G.openEnd (G.src j) = true ∨ G.openEnd (G.dst j) = true := by
  by_contra! hn
  exact hj (hs.1 j (Bool.eq_false_of_not_eq_true hn.1) (Bool.eq_false_of_not_eq_true hn.2))

theorem Adapted.avoid (h : G.Adapted B S) (hs : G.Good S) :
    span ℝ (G.Row '' {e | e ∉ B.tree ∨ e ∈ S}) = ⊤ := by
  classical
  let T := {e | e ∉ B.tree ∨ e ∈ S}
  let P := span ℝ (G.Row '' T)
  have hP : span ℝ (G.Row '' S) ≤ P := span_mono (image_mono fun _ he => Or.inr he)
  apply top_unique
  rw [←G.span_row B]
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  by_contra hj
  have hT : j ∉ T := fun hj' => hj (subset_span (mem_image_of_mem _ hj'))
  have hb : j ∈ B.tree := by by_contra hn; exact hT (Or.inl hn)
  have hS : j ∉ S := fun hn => hT (Or.inr hn)
  obtain ⟨f,hf,hfP⟩ := Submodule.exists_le_ker_of_notMem hj
  let J : B.tree := ⟨j,hb⟩
  let g := B.basis.coord J
  have hg : g (G.Row j) = 1 := by
    change B.basis.repr (G.Row J) J = 1
    rw [←B.edge_eq,B.basis.repr_self_apply,if_pos rfl]
  have hgi (i : E) (hi : i ∈ B.tree) (hij : i ≠ j) : g (G.Row i) = 0 := by
    let I : B.tree := ⟨i,hi⟩
    change B.basis.repr (G.Row I) J = 0
    rw [←B.edge_eq,B.basis.repr_self_apply,if_neg (show I ≠ J from fun t => hij (congrArg Subtype.val t))]
  let cut := fun x => f (ctVertexAxis x) ≠ 0 ∧ g (ctVertexAxis x) ≠ 0
  let U := Finset.univ.filter fun i => cut (some i)
  have he (x) : ctSide U x ↔ cut x := by
    cases x <;> simp [ctSide,U,cut]
  have hz (x) (hx : ctVertexAxis x ∈ span ℝ (G.Row '' S)) :
      f (ctVertexAxis x) = 0 ∧ g (ctVertexAxis x) = 0 := ⟨hfP (hP hx),h J hS hx⟩
  have hd : Disjoint U G.marked := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    exact (Finset.mem_filter.mp hi).2.1 (hz _ (hs.2 i hi')).1
  have hc : ctCrosses U (G.src j) (G.dst j) := by
    rw [ctCrosses,he,he]
    rw [G.row,map_sub] at hf hg
    rcases open_incident hs hS with h' | h'
    · obtain ⟨a,b⟩ := hz _ (hs.open_axis _ h')
      simp only [a,b,sub_zero] at hf hg
      simp [cut,a,hf,hg]
    · obtain ⟨a,b⟩ := hz _ (hs.open_axis _ h')
      simp only [a,b,zero_sub,ne_eq,neg_eq_zero] at hf hg
      have hn : g (ctVertexAxis (G.src j)) ≠ 0 := by intro e; simp [e] at hg
      simp [cut,a,hf,hn]
  obtain ⟨i,hij,hi⟩ := G.noBridge U hd j hc
  rw [ctCrosses,he,he] at hi
  apply hi
  by_cases hsi : i ∈ S
  · have hfi : f (G.Row i) = 0 := hfP (hP (subset_span (mem_image_of_mem _ hsi)))
    have hgi' : g (G.Row i) = 0 := h J hS (subset_span (mem_image_of_mem _ hsi))
    rw [G.row,map_sub,sub_eq_zero] at hfi hgi'
    simp only [cut,hfi,hgi']
  · have one (l : (Fin n → ℝ) →ₗ[ℝ] ℝ) (h0 : span ℝ (G.Row '' S) ≤ LinearMap.ker l)
        (hl : l (G.Row i) = 0) :
        l (ctVertexAxis (G.src i)) = 0 ∧ l (ctVertexAxis (G.dst i)) = 0 := by
      rw [G.row,map_sub,sub_eq_zero] at hl
      rcases open_incident hs hsi with h' | h'
      · exact ⟨h0 (hs.open_axis _ h'),hl.trans (h0 (hs.open_axis _ h'))⟩
      · exact ⟨hl.symm.trans (h0 (hs.open_axis _ h')),h0 (hs.open_axis _ h')⟩
    by_cases hi' : i ∈ B.tree
    · obtain ⟨a,b⟩ := one g (h J hS) (hgi i hi' hij)
      simp [cut,a,b]
    · obtain ⟨a,b⟩ := one f (hP.trans hfP)
        (hfP (subset_span (mem_image_of_mem _ (show i ∈ T from Or.inl hi'))))
      simp [cut,a,b]

variable [Fintype E] [DecidableEq E]

theorem two_trees (R : WilsonIncidenceBasis G.Row) (hs : G.Good S)
    {L : Set E} (hl : LinearIndepOn ℝ G.Row L) (hls : L ⊆ S) :
    ∃ B D : WilsonIncidenceBasis G.Row, L ⊆ (B.tree : Set E) ∧ L ⊆ (D.tree : Set E) ∧
      G.Adapted B S ∧ G.Adapted D S ∧ ∀ e, e ∈ B.tree → e ∈ D.tree → e ∈ S := by
  obtain ⟨B,hB,_,hb⟩ := G.extend_safe L S univ hl hls (subset_univ _) (by rw [image_univ,G.span_row R])
  have ha : G.Adapted B S := hb
  obtain ⟨D,hD,hT,hd⟩ := G.extend_safe L S _ hl hls (fun _ he => Or.inr he) (ha.avoid hs)
  exact ⟨B,D,hB,hD,hb,hd,fun _ h₁ h₂ => (hT h₂).resolve_left (not_not.mpr h₁)⟩

end CTPacketGraph
end UV.SectorPlane
