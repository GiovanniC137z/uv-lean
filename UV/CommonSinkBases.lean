import UV.ContinueOrderedEnvelopeRouting
import UV.HeatLinkRelativeTaylor

/-! Two grounded routings for the continuum graph. Extend a maximal
independent family of internal rows first. The mixed edges used by this
basis can all be avoided by the second basis, even for parallel edges. -/
noncomputable section
open Set Submodule
namespace UV.CommonSink
variable {E : Type} [Fintype E] [DecidableEq E] {n : ℕ}

omit [DecidableEq E] in
private theorem extend (A : E → Fin n → ℝ) {s t : Set E}
    (hi : LinearIndepOn ℝ A s) (hst : s ⊆ t) (ht : span ℝ (A '' t) = ⊤) :
    ∃ B : WilsonIncidenceBasis A, s ⊆ (B.tree : Set E) ∧ (B.tree : Set E) ⊆ t := by
  classical
  obtain ⟨S,h₁,h₂,h₃,h₄⟩ := exists_linearIndepOn_extension hi hst
  let u := S.toFinset
  have hu : (u : Set E) = S := Set.coe_toFinset _
  have he : range (fun j : u => A j) = A '' S := by rw [←hu,image_eq_range]; rfl
  have hl : LinearIndependent ℝ (fun j : u => A j) := by
    change LinearIndepOn ℝ A (u : Set E)
    rwa [hu]
  have hs : ⊤ ≤ span ℝ (range (fun j : u => A j)) := by
    rw [he,←ht]
    exact span_le.mpr h₃
  exact ⟨⟨u,Module.Basis.mk hl hs,Module.Basis.mk_apply _ _⟩,hu.symm ▸ h₂,hu.symm ▸ h₁⟩

abbrev Row (s d : E → Option (Fin n)) := (groundedNetworkIncidence s d).row
def internal (s d : E → Option (Fin n)) := {e | s e ≠ none ∧ d e ≠ none}

private def axis (i : Option (Fin n)) : Fin n → ℝ :=
  fun k => if i = some k then 1 else 0

private def scale (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := f (axis (some i)) * x i
  map_add' x y := by ext; simp [mul_add]
  map_smul' a x := by ext; simp; ring

private theorem scale_axis (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) (i : Option (Fin n)) :
    scale f (axis i) = f (axis i) • axis i := by
  ext k
  simp [scale,axis]
  split <;> simp_all

variable (s d : E → Option (Fin n))

omit [Fintype E] [DecidableEq E] in
private theorem row_axis (e : E) : Row s d e = axis (d e) - axis (s e) := rfl

omit [Fintype E] [DecidableEq E] in
private theorem mixed (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) (e : E) (he : e ∉ internal s d) :
    scale f (Row s d e) = f (Row s d e) • Row s d e ∨
    scale f (Row s d e) = -(f (Row s d e) • Row s d e) := by
  have h : axis (n := n) none = 0 := by ext; simp [axis]
  simp only [internal,mem_setOf_eq,not_and_or,not_not] at he
  rw [row_axis]
  rcases he with hs|hd
  · left; rw [hs,h,sub_zero,scale_axis]
  · right; rw [hd,h,zero_sub,map_neg,map_neg,scale_axis,neg_smul,smul_neg,neg_neg]

theorem two_bases (hs : span ℝ (range (Row s d)) = ⊤)
    (hd : ∀ j, Row s d j ∈ span ℝ (Row s d '' {e | e ≠ j})) :
    ∃ B D : WilsonIncidenceBasis (Row s d),
      ∀ e, e ∈ B.tree → e ∈ D.tree → e ∈ internal s d := by
  classical
  obtain ⟨I,hI,_,hspan,hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℝ (Row s d)) (empty_subset (internal s d))
  obtain ⟨B,hB,_⟩ := extend _ hli (subset_univ _) (by rwa [image_univ])
  let T := {e | e ∉ B.tree ∨ e ∈ internal s d}
  have ht : span ℝ (Row s d '' T) = ⊤ := by
    apply top_unique
    rw [← hs]
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases hj : j ∈ T
    · exact subset_span (mem_image_of_mem _ hj)
    have hmem : j ∈ B.tree := by by_contra h; exact hj (Or.inl h)
    have hout : j ∉ internal s d := fun h => hj (Or.inr h)
    let J : B.tree := ⟨j,hmem⟩
    let f := B.basis.coord J
    have hf : f (Row s d j) = 1 := by
      change B.basis.repr (Row s d J) J = 1
      rw [← B.edge_eq, B.basis.repr_self_apply, if_pos rfl]
    have hz (e : E) (he : e ∈ B.tree) (hne : e ≠ j) : f (Row s d e) = 0 := by
      let i : B.tree := ⟨e,he⟩
      change B.basis.repr (Row s d i) J = 0
      rw [← B.edge_eq, B.basis.repr_self_apply, if_neg (show i ≠ J from fun h => hne (congrArg Subtype.val h))]
    have hk : span ℝ (Row s d '' I) ≤ LinearMap.ker f := by
      apply span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact hz i (hB hi) (fun h => hout (h ▸ hI hi))
    let P := span ℝ (Row s d '' T)
    have hh : span ℝ (Row s d '' {e | e ≠ j}) ≤ P.comap (scale f) := by
      apply span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      change scale f (Row s d i) ∈ P
      by_cases h : i ∈ internal s d
      · have he : f (Row s d i) = 0 := hk (hspan (mem_image_of_mem _ h))
        have hiP : Row s d i ∈ P := subset_span (mem_image_of_mem _ (show i ∈ T from Or.inr h))
        rw [row_axis, map_sub] at he
        rw [row_axis,map_sub,scale_axis,scale_axis,sub_eq_zero.mp he,← smul_sub]
        exact P.smul_mem _ hiP
      · have hiP : f (Row s d i) • Row s d i ∈ P := by
          by_cases hb : i ∈ B.tree
          · rw [hz i hb hi,zero_smul]; exact P.zero_mem
          · exact P.smul_mem _ (subset_span (mem_image_of_mem _ (show i ∈ T from Or.inl hb)))
        rcases mixed s d f i h with h'|h' <;> rw [h']
        · exact hiP
        · exact P.neg_mem hiP
    have h : scale f (Row s d j) ∈ P := hh (hd j)
    rcases mixed s d f j hout with h'|h' <;> rw [h',hf,one_smul] at h
    · exact h
    · exact (P.neg_mem_iff).mp h
  obtain ⟨D,_,hD⟩ := extend _ (linearIndepOn_empty ℝ _) (empty_subset _) ht
  exact ⟨B,D,fun e he he' => (hD he').resolve_left (not_not.mpr he)⟩

end UV.CommonSink
