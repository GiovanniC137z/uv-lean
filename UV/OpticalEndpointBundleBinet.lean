import UV.RectangularCauchyBinet
import UV.OpticalEndpointBundleGram

/-! Complex Cauchy–Binet with the same unordered row sets as the routing proof. In a mixed Gram matrix the two selected determinants have opposite conjugations. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace Magnetic

open Matrix
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/- Multilinearity expands a rectangular matrix product into ordered row
choices; repeated rows subsequently vanish by alternation. -/
omit [DecidableEq I] in
theorem complex_det_ordered_expansion (M : Matrix J I ℂ) (N : Matrix I J ℂ) :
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
theorem complex_repeated_row_det_zero (N : Matrix I J ℂ) (f : J → I)
    (hf : ¬ Function.Injective f) : (N.submatrix f id).det = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hf
  apply Matrix.det_zero_of_row_eq hne
  ext k
  simp [hij]

/- Eliminate every repeated row choice without any rank assumption. -/
theorem complex_det_embedding_expansion (M : Matrix J I ℂ) (N : Matrix I J ℂ) :
    (M * N).det = ∑ f : J ↪ I,
      (∏ j, M j (f j)) * (N.submatrix f id).det := by
  classical
  rw [complex_det_ordered_expansion,
    ← Fintype.sum_subtype_add_sum_subtype (fun f : J → I => Function.Injective f)]
  have hz : (∑ f : {f : J → I // ¬Function.Injective f},
      (∏ j, M j (f.val j)) * (N.submatrix f.val id).det) = 0 := by
    apply Finset.sum_eq_zero
    intro f _
    rw [complex_repeated_row_det_zero N f.val f.property, mul_zero]
  rw [hz, add_zero]
  apply Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding J I)
  intro f
  rfl

/- The actual rectangular Cauchy--Binet identity with one summand per
unordered row set. No invertibility assumptions are needed for the identity. -/
theorem complex_cauchy_binet (M : Matrix J I ℂ) (N : Matrix I J ℂ) :
    (M * N).det = ∑ s : RoutingRowSet I J,
      (M.submatrix id (fun j => (routingRowEnum s j).1)).det *
        (N.submatrix (fun j => (routingRowEnum s j).1) id).det := by
  classical
  rw [complex_det_embedding_expansion]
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
            (σ.sign : ℂ) * (N.submatrix (fun j => (routingRowEnum s j).1) id).det := by
        convert Matrix.det_permute σ (N.submatrix (fun j => (routingRowEnum s j).1) id)
      simp_rw [hdet]
      have hp : (∑ σ : Equiv.Perm J, (∏ j, M j (routingRowSetPermutation (s, σ) j)) *
          ((σ.sign : ℂ) * (N.submatrix (fun j => (routingRowEnum s j).1) id).det)) =
          (∑ σ : Equiv.Perm J, (σ.sign : ℂ) *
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


open scoped Matrix

theorem gram_rows (A B:Matrix I J ℂ) :
    (Bᴴ*A).det=∑ s:RoutingRowSet I J,(A.submatrix (fun j=>(routingRowEnum s j).1) id).det*
      conj (B.submatrix (fun j=>(routingRowEnum s j).1) id).det := by
  rw [complex_cauchy_binet]
  refine Finset.sum_congr rfl fun s _=>?_
  rw [mul_comm]
  congr 1
  exact Matrix.det_conjTranspose _


end Magnetic

end UV.OpticalMoment
