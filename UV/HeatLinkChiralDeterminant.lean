import UV.ContinueTwoBandFredholmLimit
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! The massive skew-adjoint chiral determinant once its hopping block
is realized on Hilbert space. Both independent finite sections exhaust
the same positive determinant, at arbitrary coupling. -/

noncomputable section
open Real Matrix Filter UV.SectorPlane
open scoped ComplexInnerProductSpace ComplexOrder Topology
namespace UV.HeatLinkDeterminant

variable {I J H : Type*} [DecidableEq I] [DecidableEq J]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Sum of Gram principal minors of the mass-scaled hopping block. -/
def chiralVacuum (v : I → H) : ℝ := ∑' t : Finset I, ((Matrix.gram ℂ (fun i : t => v i)).det).re

theorem chiral_vacuum_bounds (v : I → H) (hs : Summable (fun i => ‖v i‖^2)) :
    schurNuclearDet (fun i => -v i) v=(chiralVacuum v:ℂ) ∧
    1≤chiralVacuum v ∧ chiralVacuum v≤exp (∑' i, ‖v i‖^2) := by
  classical
  let F := fun t : Finset I => (Matrix.gram ℂ (fun i : t => v i)).det
  have hF (t : Finset I) : 0≤F t := (Matrix.posSemidef_gram ℂ _).det_nonneg
  have hreal (t) : ((F t).re:ℂ)=F t := Complex.ext rfl (Complex.nonneg_iff.mp (hF t)).2
  have hbound (t) : (F t).re ≤ ∏ i∈t, ‖v i‖^2 := by
    rw [show (F t).re=‖F t‖ by rw [←hreal t,Complex.norm_real,Real.norm_of_nonneg (Complex.nonneg_iff.mp (hF t)).1]; rfl]
    apply (schur_mixed_gram_bound (fun i : t => v i) (fun i : t => v i)).trans_eq
    simpa only [pow_two] using Finset.prod_coe_sort t (fun i => ‖v i‖*‖v i‖)
  have h := schur_finset_product_summable _ (fun i => sq_nonneg ‖v i‖) hs
  have hr := h.of_nonneg_of_le (fun t => (Complex.nonneg_iff.mp (hF t)).1) hbound
  refine ⟨?_,?_,?_⟩
  · unfold chiralVacuum schurNuclearDet
    rw [Complex.ofReal_tsum (fun t : Finset I => (F t).re)]
    apply tsum_congr
    intro t
    rw [hreal]
    simp only [inner_neg_left,neg_neg,F,Matrix.gram]
    rfl
  · have hE := hr.le_tsum (∅ : Finset I) (fun t _ => (Complex.nonneg_iff.mp (hF t)).1)
    simpa only [F,Matrix.det_isEmpty,Complex.one_re] using hE
  · exact (hr.tsum_le_tsum hbound h).trans (h.tsum_le_of_sum_le (schur_partial_product_bound _ (fun i => sq_nonneg ‖v i‖) hs))

variable [CompleteSpace H]

theorem chiral_basis_independent (b : HilbertBasis I ℂ H) (d : HilbertBasis J ℂ H)
    (U : H →L[ℂ] H) (hb : Summable (fun i => ‖U (b i)‖^2))
    (hd : Summable (fun j => ‖U (d j)‖^2)) :
    chiralVacuum (fun i => U (b i)) = chiralVacuum (fun j => U (d j)) := by
  have ha := SlabKernel.square_adjoint_columns b U hb
  have ha' := SlabKernel.square_adjoint_columns d U hd
  have h := schur_nuclear_basis_independent b d (-U.adjoint) U (by simpa using ha) hb (by simpa using ha') hd
  simp only [map_neg,ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.neg_apply] at h
  rw [(chiral_vacuum_bounds (fun i => U (b i)) hb).1,(chiral_vacuum_bounds (fun j => U (d j)) hd).1] at h
  exact Complex.ofReal_injective h

/-- Actual chiral finite-section determinants with the positive mass
absorbed in the block. Positivity comes from the diagonal Gram minors. -/
theorem chiral_sections (b : HilbertBasis I ℂ H) (d : HilbertBasis J ℂ H)
    (U : H →L[ℂ] H) (hu : Summable (fun i => ‖U (b i)‖^2)) :
    let Z := chiralVacuum (fun i => U (b i))
    1≤Z ∧ Z≤exp (∑' i, ‖U (b i)‖^2) ∧
    Tendsto (fun st : Finset I × Finset J =>
      (Matrix.fromBlocks 1 (schurBetween b d st.1 st.2 (-U.adjoint))
        (schurBetween d b st.2 st.1 U) 1).det) atTop (𝓝 (Z:ℂ)) := by
  intro Z
  have hZ := chiral_vacuum_bounds (fun i => U (b i)) hu
  have ha : Summable (fun i => ‖(-U.adjoint) (b i)‖^2) := by
    simpa only [ContinuousLinearMap.neg_apply,norm_neg] using SlabKernel.square_adjoint_columns b U hu
  have h := twoBand_fredholm_independent_sections b d (-U.adjoint) U ha hu
  simp only [map_neg,ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.neg_apply,hZ.1] at h
  refine ⟨hZ.2.1,hZ.2.2,h.congr (fun s => ?_)⟩
  exact (Matrix.det_fromBlocks_one₂₂ _ _ _).symm

end UV.HeatLinkDeterminant
