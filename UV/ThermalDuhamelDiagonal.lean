import UV.ThermalDuhamelTrace

/-! The nuclear cost bounds the absolute sum of all diagonal matrix
elements in any Hilbert basis, independently of the spectral cut used. -/

noncomputable section
namespace UV.ThermalPair.Duhamel
open scoped ComplexInnerProductSpace
variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem rank_diagonal (b : HilbertBasis κ ℂ H) (S : Finset κ) (u v : H) :
    ∑ j ∈ S, ‖⟪u,b j⟫‖*‖⟪b j,v⟫‖ ≤ ‖u‖*‖v‖ := by
  have cu := b.orthonormal.sum_inner_products_le (s:=S) u
  have cv := b.orthonormal.sum_inner_products_le (s:=S) v
  have cs := Finset.sum_mul_sq_le_sq_mul_sq S (fun j => ‖⟪b j,u⟫‖) (fun j => ‖⟪b j,v⟫‖)
  have bound := cs.trans (mul_le_mul cu cv (Finset.sum_nonneg (fun j _ => sq_nonneg _)) (sq_nonneg _))
  simp_rw [norm_inner_symm u]
  nlinarith only [bound, mul_nonneg (norm_nonneg u) (norm_nonneg v)]

/-- The sum of the diagonal matrix entries of a nuclear operator. -/
def diagonalTrace (b : HilbertBasis κ ℂ H) (T : Op H) : ℂ := ∑' j, ⟪b j,T (b j)⟫

set_option maxHeartbeats 500000 in
private theorem diagonal_sums (b : HilbertBasis κ ℂ H) (u v : ι → H) {T : Op H}
    (hs : Summable (fun i => ‖u i‖*‖v i‖))
    (ht : HasSum (fun i => (innerSL ℂ (u i)).smulRight (v i)) T) :
    Summable (fun j => ‖⟪b j,T (b j)⟫‖) ∧
      (∑' j, ‖⟪b j,T (b j)⟫‖) ≤ ∑' i, ‖u i‖*‖v i‖ ∧
      diagonalTrace b T = ∑' i, ⟪u i,v i⟫ := by
  let D := fun (i : ι) (j : κ) => ⟪u i,b j⟫*⟪b j,v i⟫
  let d := fun p : ι × κ => ‖D p.1 p.2‖
  have hrow (i : ι) : Summable (fun j => d (i,j)) := by
    apply summable_of_sum_le (fun j => norm_nonneg _)
    intro S
    simpa only [d,D,norm_mul] using rank_diagonal b S (u i) (v i)
  have hcost (i : ι) : (∑' j, d (i,j)) ≤ ‖u i‖*‖v i‖ := by
    apply (hrow i).tsum_le_of_sum_le
    intro S
    simpa only [d,D,norm_mul] using rank_diagonal b S (u i) (v i)
  have hsums : Summable (fun i => ∑' j, d (i,j)) :=
    hs.of_nonneg_of_le (fun i => tsum_nonneg (fun j => norm_nonneg _)) hcost
  have hd : Summable d :=
    (summable_prod_of_nonneg (f := d) (fun _ => norm_nonneg _)).2 ⟨hrow,hsums⟩
  have diag (j : κ) : (∑' i, D i j) = ⟪b j,T (b j)⟫ := by
    have terms := ((ContinuousLinearMap.apply ℂ H (b j)).hasSum ht).mapL (innerSL ℂ (b j))
    simpa only [D,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.smulRight_apply,innerSL_apply,inner_smul_right] using terms.tsum_eq
  have hcol (j : κ) : Summable (fun i => ‖D i j‖) := hd.prod_symm.prod_factor j
  have ds (j : κ) : ‖⟪b j,T (b j)⟫‖ ≤ ∑' i, d (i,j) :=
    diag j ▸ norm_tsum_le_tsum_norm (hcol j)
  have hcols : Summable (fun j => ∑' i, d (i,j)) := hd.prod_symm.prod
  have hdiag := hcols.of_nonneg_of_le (fun j => norm_nonneg _) ds
  have exchange := Summable.tsum_comm (f := fun i j => d (i,j)) hd
  refine ⟨hdiag,(hdiag.tsum_le_tsum ds hcols).trans (exchange.trans_le (hsums.tsum_le_tsum hcost hs)),?_⟩
  change (∑' j, ⟪b j,T (b j)⟫) = _
  simp_rw [←diag]
  rw [(hd.of_norm : Summable (Function.uncurry D)).tsum_comm]
  exact tsum_congr (fun i => b.tsum_inner_mul_inner (u i) (v i))

/-- Evaluate the trace directly from an absolutely summable rank-one expansion. -/
theorem diagonalTrace_of_rank_series (b : HilbertBasis κ ℂ H) (u v : ι → H) {T : Op H}
    (hs : Summable (fun i => ‖u i‖*‖v i‖))
    (ht : HasSum (fun i => (innerSL ℂ (u i)).smulRight (v i)) T) :
    diagonalTrace b T = ∑' i, ⟪u i,v i⟫ := (diagonal_sums b u v hs ht).2.2

/-- Absolute summability includes the entire basis and all multiplicities. -/
theorem NuclearCost.diagonal {T : Op H} {K : ℝ} (h : NuclearCost ι T K) (b : HilbertBasis κ ℂ H) :
    Summable (fun j => ‖⟪b j,T (b j)⟫‖) ∧ (∑' j, ‖⟪b j,T (b j)⟫‖)≤K := by
  obtain ⟨u,v,hs,hk,ht⟩ := h
  obtain ⟨sm,bound,_⟩ := diagonal_sums b u v hs ht
  exact ⟨sm,bound.trans hk⟩

/-- A change of complete Hilbert basis preserves the nuclear trace. -/
theorem NuclearCost.diagonalTrace_eq {ξ : Type*} {T : Op H} {K : ℝ} (h : NuclearCost ι T K)
    (a : HilbertBasis κ ℂ H) (b : HilbertBasis ξ ℂ H) :
    diagonalTrace a T = diagonalTrace b T := by
  obtain ⟨u,v,hs,_,ht⟩ := h
  exact (diagonal_sums a u v hs ht).2.2.trans (diagonal_sums b u v hs ht).2.2.symm

end UV.ThermalPair.Duhamel
