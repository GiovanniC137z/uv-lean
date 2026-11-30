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

/-- Absolute summability includes the entire basis and all multiplicities. -/
theorem NuclearCost.diagonal {T : Op H} {K : ℝ} (h : NuclearCost ι T K) (b : HilbertBasis κ ℂ H) :
    Summable (fun j => ‖⟪b j,T (b j)⟫‖) ∧ (∑' j, ‖⟪b j,T (b j)⟫‖)≤K := by
  obtain ⟨u,v,hs,hk,ht⟩ := h
  let d := fun (i : ι) (j : κ) => ‖⟪u i,b j⟫‖*‖⟪b j,v i⟫‖
  have dpos (i j) : 0≤d i j := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have each (j : κ) : Summable (fun i => d i j) := by
    apply hs.of_nonneg_of_le (fun i => dpos i j)
    intro i
    simpa only [b.orthonormal.norm_eq_one, mul_one,one_mul] using
      mul_le_mul (norm_inner_le_norm (u i) (b j)) (norm_inner_le_norm (b j) (v i))
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have diag (j : κ) : ‖⟪b j,T (b j)⟫‖ ≤ ∑' i, d i j := by
    have terms := ((ContinuousLinearMap.apply ℂ H (b j)).hasSum ht).mapL (innerSL ℂ (b j))
    have eq : HasSum (fun i => ⟪u i,b j⟫*⟪b j,v i⟫) ⟪b j,T (b j)⟫ := by
      simpa [ContinuousLinearMap.smulRight_apply,inner_smul_right] using terms
    rw [←eq.tsum_eq]
    simpa only [norm_mul] using norm_tsum_le_tsum_norm (show Summable
      (fun i => ‖⟪u i,b j⟫*⟪b j,v i⟫‖) by simpa only [norm_mul] using each j)
  have bound (S : Finset κ) : (∑ j ∈ S, ‖⟪b j,T (b j)⟫‖) ≤ K := by
    calc
      _ ≤ ∑ j ∈ S, ∑' i, d i j := Finset.sum_le_sum (fun j _ => diag j)
      _ = ∑' i, ∑ j ∈ S, d i j := (Summable.tsum_finsetSum (fun j (_ : j ∈ S) => each j)).symm
      _ ≤ ∑' i, ‖u i‖*‖v i‖ := (summable_sum (fun j (_ : j∈S) => each j)).tsum_le_tsum
        (fun i => rank_diagonal b S (u i) (v i)) hs
      _ ≤ K := hk
  have sm := summable_of_sum_le (fun j => norm_nonneg ⟪b j,T (b j)⟫) bound
  exact ⟨sm,sm.tsum_le_of_sum_le bound⟩

end UV.ThermalPair.Duhamel
