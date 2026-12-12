import UV.HeatLinkPairedSchur
import UV.ExpandedFredholmAnalyticDiracCompletion

/-! Identification with the ordinary Fredholm convention. For any
nuclear representation of minus the normalized skew operator, the
ordinary determinant is the same paired limit. On the Gram side a
nuclear representation is constructed from the square columns alone. -/
noncomputable section
open Filter UV.SectorPlane UV.ExpandedFredholm Matrix
open scoped Topology ComplexInnerProductSpace
namespace UV.HeatLinkDeterminant
variable {I J L : Type*} {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

private def slots (s : Finset I) (t : Finset J) : (s ⊕ t) ≃ ↥(s.disjSum t) where
  toFun
    | .inl i => ⟨.inl i.val,Finset.inl_mem_disjSum.mpr i.property⟩
    | .inr j => ⟨.inr j.val,Finset.inr_mem_disjSum.mpr j.property⟩
  invFun
    | ⟨.inl i,h⟩ => .inl ⟨i,Finset.inl_mem_disjSum.mp h⟩
    | ⟨.inr j,h⟩ => .inr ⟨j,Finset.inr_mem_disjSum.mp h⟩
  left_inv := by rintro (i|j) <;> rfl
  right_inv := by rintro ⟨(_|_),_⟩ <;> rfl

private theorem sections_cofinal :
    Tendsto (fun p : Finset I × Finset J => p.1.disjSum p.2) atTop atTop := by
  apply tendsto_atTop.2
  intro s
  filter_upwards [eventually_ge_atTop (s.toLeft,s.toRight)] with p hp
  exact Finset.subset_disjSum.mpr hp

variable [DecidableEq I] [DecidableEq J] [DecidableEq L]

theorem ordinary_agreement (d : HilbertBasis I ℂ H) (f : HilbertBasis J ℂ H)
    (U : H →L[ℂ] H) (hs : Summable (fun i => ‖U (d i)‖^2))
    (b : HilbertBasis (I ⊕ J) ℂ X) (v u : L → X)
    (hn : Summable (fun j => ‖v j‖ * ‖u j‖))
    (h : ∀ i j, -⟪b i,nuclearOperator v u (b j)⟫ =
      fromBlocks (0 : Matrix I I ℂ) (fun i j => ⟪d i,(-U.adjoint) (f j)⟫)
        (fun i j => ⟪f i,U (d j)⟫) (0 : Matrix J J ℂ) i j) :
    schurNuclearDet v u = (chiralVacuum (fun i => U (d i)) : ℂ) := by
  have hh := (nuclear_basis_section_det_tendsto b v u hn).comp (sections_cofinal (I:=I) (J:=J))
  apply tendsto_nhds_unique _ (chiral_sections d f U hs).2.2
  apply hh.congr
  rintro ⟨s,t⟩
  change (1 - nuclearBasisSection b (s.disjSum t) (nuclearOperator v u)).det = _
  rw [← Matrix.det_submatrix_equiv_self (slots s t)]
  congr 1
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [slots,Matrix.one_apply,nuclearBasisSection,schurBetween,sub_eq_add_neg,h,Subtype.ext_iff]

omit [DecidableEq I] in
theorem gram_nuclear (d : HilbertBasis I ℂ H) (U : H →L[ℂ] H)
    (hs : Summable (fun i => ‖U (d i)‖^2)) :
    let v := fun i => U.adjoint (d i)
    Summable (fun i => ‖v i‖ * ‖v i‖) ∧ nuclearOperator v v = U.adjoint.comp U := by
  intro v
  have h := SlabKernel.nuclear_product d U U.adjoint hs (SlabKernel.square_adjoint_columns d U hs)
  exact ⟨h.1,h.2.tsum_eq⟩

end UV.HeatLinkDeterminant
