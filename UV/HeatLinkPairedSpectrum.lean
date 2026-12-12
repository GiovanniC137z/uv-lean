import UV.HeatLinkJointVacuum
import UV.ThermalCompactSpectrum

/-! The compact Gram operator of the actual chiral hopping block.
No injectivity is assumed. Zero singular directions contribute no factor
to the relative vacuum. -/
noncomputable section
open MeasureTheory Filter Metric UV.SectorPlane
open scoped Topology ComplexInnerProductSpace
namespace UV.HeatLinkDeterminant
variable {I : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem compact_rank_one (l : H →L[ℂ] ℂ) (v : H) :
    IsCompactOperator (l.smulRight v) := by
  apply (isCompactOperator_iff_image_closedBall_subset_compact (l.smulRight v).toLinearMap zero_lt_one).mpr
  refine ⟨(fun a : ℂ => a • v) '' closedBall 0 ‖l‖,
    (isCompact_closedBall _ _).image (continuous_id.smul continuous_const),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have cap := (l.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) (by simpa using hx))
  exact ⟨l x,by simpa using cap,rfl⟩

theorem gram_compact (b : HilbertBasis I ℂ H) (U : H →L[ℂ] H)
    (hs : Summable (fun i => ‖U (b i)‖^2)) : IsCompactOperator (U.adjoint.comp U) := by
  classical
  have h := (SlabKernel.nuclear_product b U U.adjoint hs
    (SlabKernel.square_adjoint_columns b U hs)).2
  apply (isClosed_setOf_isCompactOperator (σ₁₂ := RingHom.id ℂ) (M₁ := H) (M₂ := H)).mem_of_tendsto h
  refine .of_forall fun s => ?_
  change IsCompactOperator (∑ i ∈ s, (innerSL ℂ (U.adjoint (b i))).smulRight (U.adjoint (b i)) : H →L[ℂ] H)
  induction s using Finset.induction with
  | empty => simpa using (isCompactOperator_zero (M₁ := H) (M₂ := H))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (compact_rank_one _ _).add ih

universe u
theorem singular_basis {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (b : HilbertBasis I ℂ X) (U : X →L[ℂ] X)
    (hs : Summable (fun i => ‖U (b i)‖^2)) :
    ∃ (J : Type u) (d : HilbertBasis J ℂ X),
      ∀ i, U.adjoint (U (d i)) = ((‖U (d i)‖^2 : ℝ):ℂ) • d i := by
  have hsym : (U.adjoint.comp U).toLinearMap.IsSymmetric := by
    intro x y
    change ⟪U.adjoint (U x),y⟫ = ⟪x,U.adjoint (U y)⟫
    rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right]
  obtain ⟨J,d,z,hz⟩ := ThermalPair.compact_complex_eigenbasis _ (gram_compact b U hs) hsym
  refine ⟨J,d,fun i => ?_⟩
  have he : U.adjoint (U (d i)) = z i • d i := hz i
  have val := congrArg (fun x => ⟪d i,x⟫) he
  dsimp only at val
  rw [ContinuousLinearMap.adjoint_inner_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K,d.orthonormal.norm_eq_one] at val
  have h : ((‖U (d i)‖^2 : ℝ):ℂ) = z i := by simpa using val
  rw [he,h]

theorem singular_gram [DecidableEq I] (b : HilbertBasis I ℂ H) (U : H →L[ℂ] H)
    (he : ∀ i, U.adjoint (U (b i)) = ((‖U (b i)‖^2 : ℝ):ℂ) • b i) (s : Finset I) :
    Matrix.gram ℂ (fun i : s => U (b i)) =
      Matrix.diagonal (fun i : s => ((‖U (b i)‖^2 : ℝ):ℂ)) := by
  ext i j
  change ⟪U (b i),U (b j)⟫ = _
  rw [← ContinuousLinearMap.adjoint_inner_right,he,inner_smul_right,
    orthonormal_iff_ite.mp b.orthonormal,Matrix.diagonal_apply]
  by_cases h : i = j
  · simp [h]
  simp [h,show i.val ≠ j.val from fun e => h (Subtype.ext e)]

theorem singular_product [DecidableEq I] (b : HilbertBasis I ℂ H) (U : H →L[ℂ] H)
    (hs : Summable (fun i => ‖U (b i)‖^2))
    (he : ∀ i, U.adjoint (U (b i)) = ((‖U (b i)‖^2 : ℝ):ℂ) • b i) :
    HasProd (fun i => 1 + ‖U (b i)‖^2) (chiralVacuum (fun i => U (b i))) := by
  have h := schur_finset_product_summable _ (fun i => sq_nonneg ‖U (b i)‖) hs
  have hv : chiralVacuum (fun i => U (b i)) =
      ∑' s : Finset I, ∏ i ∈ s, ‖U (b i)‖^2 := by
    apply tsum_congr
    intro s
    rw [singular_gram b U he,Matrix.det_diagonal,←Complex.ofReal_prod,Complex.ofReal_re,
      Finset.prod_coe_sort s (fun i => ‖U (b i)‖^2)]
  rw [hv]
  exact hasProd_one_add_of_hasSum_prod h.hasSum

end UV.HeatLinkDeterminant
