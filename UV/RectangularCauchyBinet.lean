import UV.WeightedQuadraticCompletion
import Mathlib.Data.Fintype.EquivFin

/-! Rectangular Cauchy--Binet with one term for each unordered selected row
set. The finite-set enumeration is arbitrary and the determinant products are
independent of its orientation. -/
noncomputable section
open scoped BigOperators Matrix
open Matrix

namespace UV

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/- A selected unordered row set of the required cardinality. -/
abbrev RoutingRowSet (I J : Type*) [Fintype J] :=
  {s : Finset I // s.card = Fintype.card J}

/- An arbitrary fixed enumeration, used twice so orientation signs cancel. -/
def routingRowEnum (s : RoutingRowSet I J) : J ≃ s.1 :=
  Fintype.equivOfCardEq (by simpa using s.2.symm)

def routingRowSetPermutation (u : RoutingRowSet I J × Equiv.Perm J) : J ↪ I :=
  ⟨fun j => (routingRowEnum u.1 (u.2 j)).1,
    Subtype.val_injective.comp ((routingRowEnum u.1).injective.comp u.2.injective)⟩

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem routingRowSetPermutation_image (u : RoutingRowSet I J × Equiv.Perm J) :
    Finset.univ.map (routingRowSetPermutation u) = u.1.1 := by
  ext i
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact (routingRowEnum u.1 (u.2 j)).2
  · intro hi
    obtain ⟨j, hj⟩ := (routingRowEnum u.1).surjective ⟨i, hi⟩
    obtain ⟨k, hk⟩ := u.2.surjective j
    refine ⟨k, ?_⟩
    simp only [routingRowSetPermutation, Function.Embedding.coeFn_mk, hk, hj]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem routingRowSetPermutation_bijective :
    Function.Bijective (routingRowSetPermutation (I := I) (J := J)) := by
  constructor
  · rintro ⟨s, p⟩ ⟨t, q⟩ h
    have hs : s = t := by
      apply Subtype.ext
      rw [← routingRowSetPermutation_image (s, p), ← routingRowSetPermutation_image (t, q), h]
    subst t
    have hp : p = q := by
      apply Equiv.ext
      intro j
      apply (routingRowEnum s).injective
      apply Subtype.ext
      exact DFunLike.congr_fun h j
    subst q
    rfl
  · intro e
    let s : RoutingRowSet I J := ⟨Finset.univ.map e, by simp⟩
    let f : J → s.1 := fun j => ⟨e j, Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
    have hf : Function.Bijective f := by
      constructor
      · intro x y h
        exact e.injective (congrArg Subtype.val h)
      · rintro ⟨i, hi⟩
        rcases Finset.mem_map.mp hi with ⟨j, _, hj⟩
        exact ⟨j, Subtype.ext hj⟩
    let e' : J ≃ s.1 := Equiv.ofBijective f hf
    refine ⟨(s, e'.trans (routingRowEnum s).symm), ?_⟩
    apply Function.Embedding.ext
    intro j
    simp [routingRowSetPermutation, e', f]

/- Multilinearity expands a rectangular matrix product into ordered row
choices; repeated rows subsequently vanish by alternation. -/
omit [DecidableEq I] in
theorem rectangular_det_ordered_expansion (M : Matrix J I ℝ) (N : Matrix I J ℝ) :
    (M * N).det = ∑ f : J → I,
      (∏ j, M j (f j)) * (N.submatrix f id).det := by
  have hrows : M * N = fun j => ∑ i, M j i • N i := by
    ext j k
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [hrows]
  change Matrix.detRowAlternating.toMultilinearMap (fun j => ∑ i, M j i • N i) = _
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [MultilinearMap.map_smul_univ]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem rectangular_repeated_row_det_zero (N : Matrix I J ℝ) (f : J → I)
    (hf : ¬ Function.Injective f) : (N.submatrix f id).det = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hf
  apply Matrix.det_zero_of_row_eq hne
  ext k
  simp [hij]

/- Eliminate every repeated row choice without any rank assumption. -/
theorem rectangular_det_embedding_expansion (M : Matrix J I ℝ) (N : Matrix I J ℝ) :
    (M * N).det = ∑ f : J ↪ I,
      (∏ j, M j (f j)) * (N.submatrix f id).det := by
  classical
  rw [rectangular_det_ordered_expansion,
    ← Fintype.sum_subtype_add_sum_subtype (fun f : J → I => Function.Injective f)]
  have hz : (∑ f : {f : J → I // ¬Function.Injective f},
      (∏ j, M j (f.val j)) * (N.submatrix f.val id).det) = 0 := by
    apply Finset.sum_eq_zero
    intro f _
    rw [rectangular_repeated_row_det_zero N f.val f.property, mul_zero]
  rw [hz, add_zero]
  apply Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding J I)
  intro f
  rfl

/- The actual rectangular Cauchy--Binet identity with one summand per
unordered row set. No invertibility assumptions are needed for the identity. -/
theorem rectangular_cauchy_binet (M : Matrix J I ℝ) (N : Matrix I J ℝ) :
    (M * N).det = ∑ s : RoutingRowSet I J,
      (M.submatrix id (fun j => (routingRowEnum s j).1)).det *
        (N.submatrix (fun j => (routingRowEnum s j).1) id).det := by
  classical
  rw [rectangular_det_embedding_expansion]
  calc
    _ = ∑ u : RoutingRowSet I J × Equiv.Perm J,
        (∏ j, M j (routingRowSetPermutation u j)) *
          (N.submatrix (routingRowSetPermutation u) id).det :=
      (Fintype.sum_bijective routingRowSetPermutation routingRowSetPermutation_bijective
        _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      have hdet (σ : Equiv.Perm J) :
          (N.submatrix (routingRowSetPermutation (s, σ)) id).det =
            (σ.sign : ℝ) * (N.submatrix (fun j => (routingRowEnum s j).1) id).det := by
        convert Matrix.det_permute σ (N.submatrix (fun j => (routingRowEnum s j).1) id)
      simp_rw [hdet]
      have hp : (∑ σ : Equiv.Perm J, (∏ j, M j (routingRowSetPermutation (s, σ) j)) *
          ((σ.sign : ℝ) * (N.submatrix (fun j => (routingRowEnum s j).1) id).det)) =
          (∑ σ : Equiv.Perm J, (σ.sign : ℝ) *
            ∏ j, M j (routingRowSetPermutation (s, σ) j)) *
            (N.submatrix (fun j => (routingRowEnum s j).1) id).det := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro σ _
        ring
      rw [hp]
      congr 1
      rw [← Matrix.det_transpose, Matrix.det_apply']
      apply Finset.sum_congr rfl
      intro σ _
      rfl

/-- Literal unordered-row Cauchy--Binet expansion `eq:CB-appendix`. -/
theorem weightedRoutingGram_cauchy_binet (C : Matrix I J ℝ) (w : I → ℝ) :
    (weightedRoutingGram C w).det = ∑ s : RoutingRowSet I J,
      (C.submatrix (fun j => (routingRowEnum s j).1) id).det ^ 2 *
        ∏ i ∈ s.1, w i := by
  classical
  rw [weightedRoutingGram, rectangular_cauchy_binet]
  apply Finset.sum_congr rfl
  intro s _
  have hm : (C.transpose * Matrix.diagonal w).submatrix id
      (fun j => (routingRowEnum s j).1) =
      (C.submatrix (fun j => (routingRowEnum s j).1) id).transpose *
        Matrix.diagonal (fun j => w (routingRowEnum s j).1) := by
    ext i j
    simp
  rw [hm, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  have hp : (∏ j, w (routingRowEnum s j).1) = ∏ i ∈ s.1, w i := by
    rw [(routingRowEnum s).prod_comp (fun i => w i.1), Finset.prod_coe_sort]
  rw [hp]
  ring

/-- The mixed determinant used in the second Cramer expansion. -/
theorem weightedRouting_mixed_cauchy_binet (C D : Matrix I J ℝ) (w : I → ℝ) :
    (C.transpose * Matrix.diagonal w * D).det = ∑ s : RoutingRowSet I J,
      (C.submatrix (fun j => (routingRowEnum s j).1) id).det *
        (D.submatrix (fun j => (routingRowEnum s j).1) id).det *
        ∏ i ∈ s.1, w i := by
  classical
  rw [rectangular_cauchy_binet]
  apply Finset.sum_congr rfl
  intro s _
  have hm : (C.transpose * Matrix.diagonal w).submatrix id
      (fun j => (routingRowEnum s j).1) =
      (C.submatrix (fun j => (routingRowEnum s j).1) id).transpose *
        Matrix.diagonal (fun j => w (routingRowEnum s j).1) := by
    ext i j
    simp
  rw [hm, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  have hp : (∏ j, w (routingRowEnum s j).1) = ∏ i ∈ s.1, w i := by
    rw [(routingRowEnum s).prod_comp (fun i => w i.1), Finset.prod_coe_sort]
  rw [hp]
  ring

/-- Both equalities of `eq:Cramer-shift`, with the Gram determinant proved
positive from source rank and width hypotheses. -/
theorem weightedRoutingShift_cramer_expansion (C : Matrix I J ℝ) (w R : I → ℝ)
    (hw : ∀ i, 0 < w i) (hC : Function.Injective C.mulVec) (j : J) :
    weightedRoutingShift C w R j =
      (∑ s : RoutingRowSet I J,
        (C.submatrix (fun k => (routingRowEnum s k).1) id).det *
          ((C.updateCol j R).submatrix (fun k => (routingRowEnum s k).1) id).det *
          ∏ i ∈ s.1, w i) / (weightedRoutingGram C w).det := by
  rw [weightedRoutingShift_cramer C w R hw hC,
    weightedRouting_mixed_cauchy_binet]

end UV
