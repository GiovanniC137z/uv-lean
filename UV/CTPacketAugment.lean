import UV.CTPacketFixed

/-! A marked vertex supplies one free four-vector after elimination
of overall conservation. Represent it by an auxiliary edge oriented
from that mark to ground. The auxiliary star is independent and both
bases can be chosen to contain all of its edges. -/

noncomputable section
open Set Submodule MeasureTheory UV.CommonSink
open scoped Topology

namespace UV.SectorPlane
namespace CTPacketGraph
variable {E : Type} {n : ℕ} (G : CTPacketGraph E n)


abbrev Aug := E ⊕ ↥G.marked
abbrev Transfers := ↥G.marked → OSFourSpace

def augmented : CTPacketGraph G.Aug n where
  src := Sum.elim G.src (fun j => some j.val)
  dst := Sum.elim G.dst (fun _ => none)
  openEnd := G.openEnd
  marked := G.marked
  hopen := G.hopen
  noBridge := by
    intro U hU j hj
    cases j with
    | inl e =>
      obtain ⟨i,hi,hc⟩ := G.noBridge U hU e hj
      exact ⟨.inl i,fun h => hi (Sum.inl.inj h),hc⟩
    | inr i =>
      have hn : i.val ∉ U := Finset.disjoint_right.mp hU i.property
      change ctCrosses U (some i.val) none at hj
      simp [ctCrosses,ctSide,hn] at hj

def starEdges : Set G.Aug := range (Sum.inr : ↥G.marked → G.Aug)

theorem aug_row (i : E) : G.augmented.Row (Sum.inl i) = G.Row i := rfl

theorem aux_row (i : ↥G.marked) : G.augmented.Row (Sum.inr i) = -ctVertexAxis (some i.val) := by
  change ctVertexAxis none - ctVertexAxis (some i.val) = _
  rw [ct_axis_none,zero_sub]

variable [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem star_independent : LinearIndepOn ℝ G.augmented.Row G.starEdges := by
  classical
  change LinearIndependent ℝ (fun i : G.starEdges => G.augmented.Row i.val)
  apply Fintype.linearIndependent_iff.mpr
  intro f hf j
  obtain ⟨i,hi⟩ := j.property
  have he := congrFun hf i.val
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
  rw [Finset.sum_eq_single j] at he
  · rw [←hi,G.aux_row] at he
    simpa [ctVertexAxis] using he
  · intro k _ hk
    obtain ⟨i',hi'⟩ := k.property
    have hne : i'.val ≠ i.val := fun h => hk (Subtype.ext
      (hi'.symm.trans ((congrArg Sum.inr (Subtype.ext h)).trans hi)))
    rw [←hi',G.aux_row]
    simp [ctVertexAxis,hne]
  · simp

omit [Fintype E] [DecidableEq E] in
theorem star_good (δ : ℝ) (q : G.Aug → OSFourSpace) :
    G.augmented.Good (G.starEdges ∪ G.augmented.safe δ q) := by
  refine ⟨fun _ a b => Or.inr (Or.inr ⟨a,b⟩),fun i hi => ?_⟩
  let j : ↥G.marked := ⟨i,hi⟩
  have h : G.augmented.Row (Sum.inr j) ∈
      span ℝ (G.augmented.Row '' (G.starEdges ∪ G.augmented.safe δ q)) :=
    subset_span (mem_image_of_mem _ (Or.inl (show Sum.inr j ∈ G.starEdges from ⟨j,rfl⟩)))
  rw [G.aux_row] at h
  exact (Submodule.neg_mem_iff _).mp h

omit [DecidableEq E] in
theorem aug_routing (R : WilsonIncidenceBasis G.Row) :
    Nonempty (WilsonIncidenceBasis G.augmented.Row) := by
  apply wilson_incidence_basis_exists
  apply top_unique
  rw [←G.span_row R]
  apply span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨Sum.inl i,rfl⟩

def injection (b : G.Transfers) (j : Fin n) : OSFourSpace :=
  if h : j ∈ G.marked then b ⟨j,h⟩ else 0

omit [Fintype E] [DecidableEq E] in
theorem star_sum (b : G.Transfers) (l : Fin 4) :
    (∑ i : ↥G.marked, (b i l) • G.augmented.Row (Sum.inr i)) = -(fun j => G.injection b j l) := by
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,G.aux_row,Pi.neg_apply]
  by_cases hj : j ∈ G.marked
  · rw [Finset.sum_eq_single (⟨j,hj⟩ : ↥G.marked)]
    · simp [injection,hj,ctVertexAxis]
    · intro i _ hne
      have hi : i.val ≠ j := fun h => hne (Subtype.ext h)
      simp [ctVertexAxis,hi]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [injection,hj]
    · intro i _
      have hi : i.val ≠ j := fun h => hj (h ▸ i.property)
      simp [ctVertexAxis,hi]

end CTPacketGraph
end UV.SectorPlane
