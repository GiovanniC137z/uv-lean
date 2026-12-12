import UV.HeatLinkNuclearAgreement

/-! Ordinary determinant equality for the paired Schur reduction.
The convention in `schurNuclearDet` is det(I − A), so the nuclear
families on the two sides represent −T/m and −W*W/m². -/
noncomputable section
open Filter UV.SectorPlane UV.ExpandedFredholm Matrix
open scoped Topology ComplexInnerProductSpace
namespace UV.HeatLinkDeterminant
variable {I J L : Type*} {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [DecidableEq I] [DecidableEq J] [DecidableEq L]

theorem gram_ordinary (d : HilbertBasis I ℂ H) (U : H →L[ℂ] H)
    (hs : Summable (fun i => ‖U (d i)‖^2)) :
    let w := fun i => U.adjoint (d i)
    Summable (fun i => ‖-w i‖ * ‖w i‖) ∧
      nuclearOperator (fun i => -w i) w = -(U.adjoint.comp U) ∧
      schurNuclearDet (fun i => -w i) w = (chiralVacuum (fun i => U (d i)) : ℂ) := by
  intro w
  obtain ⟨hn,he⟩ := gram_nuclear d U hs
  have h : Summable (fun i => ‖-w i‖ * ‖w i‖) := by simpa only [norm_neg] using hn
  have hv : nuclearOperator (fun i => -w i) w = -(U.adjoint.comp U) := by
    rw [←he]
    unfold nuclearOperator
    rw [←tsum_neg]
    apply tsum_congr
    intro i
    ext x
    simp [nuclear_rank_one_apply,w]
  refine ⟨h,hv,?_⟩
  have hlim := nuclear_basis_section_det_tendsto d _ _ h
  rw [hv] at hlim
  apply tendsto_nhds_unique _ (gram_sections U d hs)
  apply hlim.congr
  intro s
  congr 1
  ext i j
  simp [nuclearBasisSection,schurBetween,sub_eq_add_neg]

theorem ordinary_schur (d : HilbertBasis I ℂ H) (f : HilbertBasis J ℂ H)
    (U : H →L[ℂ] H) (hs : Summable (fun i => ‖U (d i)‖^2))
    (b : HilbertBasis (I ⊕ J) ℂ X) (v u : L → X)
    (hn : Summable (fun j => ‖v j‖ * ‖u j‖))
    (h : ∀ i j, -⟪b i,nuclearOperator v u (b j)⟫ =
      fromBlocks (0 : Matrix I I ℂ) (fun i j => ⟪d i,(-U.adjoint) (f j)⟫)
        (fun i j => ⟪f i,U (d j)⟫) (0 : Matrix J J ℂ) i j)
    {m : ℝ} (hm : 0<m) :
    schurNuclearDet v u =
      schurNuclearDet (fun i => -U.adjoint (d i)) (fun i => U.adjoint (d i)) ∧
      (∀ x, (blockInverse U m (x,0)).1 = plusInverse U m x) ∧
      ‖plusInverse U m‖ ≤ m⁻¹ := by
  exact ⟨(ordinary_agreement d f U hs b v u hn h).trans (gram_ordinary d U hs).2.2.symm,
    schur_projection U hm⟩
end UV.HeatLinkDeterminant
