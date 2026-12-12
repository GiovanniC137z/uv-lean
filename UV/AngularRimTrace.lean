import UV.ExpandedHilbertSchmidtPreparation

/-! The fixed-copy contour trace in an arbitrary Hilbert space. The two
unitaries represent the two source choices in the same GT evolution. -/
noncomputable section
namespace UV.GTContour
open scoped ComplexInnerProductSpace

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]

omit [CompleteSpace H] in
private theorem parseval (C : HilbertBasis κ ℂ H) (v : H) :
    HasSum (fun j => ‖⟪C j,v⟫‖^2) (‖v‖^2) := by
  apply Complex.hasSum_ofReal.mp
  have h := C.hasSum_inner_mul_inner v v
  rw [inner_self_eq_norm_sq_to_K] at h
  simp only [Complex.ofReal_pow]
  apply h.congr_fun
  intro j
  rw [←Complex.ofReal_pow, ←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,
    inner_conj_symm]

omit [CompleteSpace H] in
private theorem square_summable (C : HilbertBasis κ ℂ H)
    (ψ : ι → H) (hψ : HasSum (fun i => ‖ψ i‖^2) 1) (U : H ≃ₗᵢ[ℂ] H) :
    Summable (fun p : ι × κ => ‖⟪C p.2,U (ψ p.1)⟫‖^2) := by
  apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
  refine ⟨fun i => (parseval C (U (ψ i))).summable,?_⟩
  apply hψ.summable.congr
  intro i
  rw [(parseval C (U (ψ i))).tsum_eq,U.norm_map]

/-- Expanding ρ as √ρ √ρ† yields a common absolutely convergent double
series for the two-source trace. The summing basis C is arbitrary. -/
theorem rotated_trace (B : HilbertBasis ι ℂ H) (C : HilbertBasis κ ℂ H)
    (S : H →L[ℂ] H) (hS : HasSum (fun i => ‖S (B i)‖^2) 1)
    (U V : H ≃ₗᵢ[ℂ] H) :
    HasSum (fun j => ⟪C j,U (S (S.adjoint (V.symm (C j))))⟫)
      (∑' i, ⟪V (S (B i)), U (S (B i))⟫) := by
  let ψ := fun i => S (B i)
  let F := fun i j => ⟪V (ψ i), C j⟫ * ⟪C j,U (ψ i)⟫
  have hf : Summable (Function.uncurry F) := by
    apply Summable.of_norm_bounded
      ((square_summable C ψ hS V).add (square_summable C ψ hS U))
    intro p
    dsimp only [Function.uncurry,F]
    rw [norm_mul,norm_inner_symm (V (ψ p.1))]
    nlinarith [sq_nonneg (‖⟪C p.2,V (ψ p.1)⟫‖ - ‖⟪C p.2,U (ψ p.1)⟫‖),
      sq_nonneg ‖⟪C p.2,V (ψ p.1)⟫‖,sq_nonneg ‖⟪C p.2,U (ψ p.1)⟫‖]
  have row (i : ι) : ∑' j, F i j = ⟪V (ψ i), U (ψ i)⟫ :=
    (C.hasSum_inner_mul_inner _ _).tsum_eq
  have col (j : κ) : ∑' i, F i j = ⟪C j,U (S (S.adjoint (V.symm (C j))))⟫ := by
    let w := U.symm (C j)
    let v := V.symm (C j)
    have hinner (x : H) : ⟪C j,U x⟫ = ⟪w,x⟫ :=
      by simpa [w] using (U.symm.inner_map_eq_flip (C j) x).symm
    rw [hinner,←ContinuousLinearMap.adjoint_inner_left,
      ← (B.hasSum_inner_mul_inner (S.adjoint w) (S.adjoint v)).tsum_eq]
    apply tsum_congr
    intro i
    unfold F
    rw [V.inner_map_eq_flip,hinner,ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right,mul_comm]
  have hs : Summable (fun j => ∑' i, F i j) := hf.prod_symm.prod
  have he : ∑' j, ∑' i, F i j = ∑' i, ⟪V (ψ i), U (ψ i)⟫ :=
    (Summable.tsum_comm hf).trans (tsum_congr row)
  rw [←he]
  exact hs.hasSum.congr_fun fun j => (col j).symm


/-- The hypothesis only specifies the trace in one basis. -/
def Normalized (B : HilbertBasis ι ℂ H) (ρ : H →L[ℂ] H) : Prop :=
  ρ.IsPositive ∧ HasSum (fun i => ⟪B i,ρ (B i)⟫) 1

theorem root_weights (B : HilbertBasis ι ℂ H) {ρ : H →L[ℂ] H} (h : Normalized B ρ) :
    HasSum (fun i => ‖(CFC.sqrt ρ) (B i)‖^2) 1 := by
  obtain ⟨hsa,he,_⟩ := ExpandedHilbertSchmidt.positive_square_root ρ h.1
  apply Complex.hasSum_ofReal.mp
  rw [Complex.ofReal_one]
  apply h.2.congr_fun
  intro i
  nth_rw 2 [←he]
  rw [ContinuousLinearMap.comp_apply,←ContinuousLinearMap.adjoint_inner_left,
    hsa,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

def Z (C : HilbertBasis κ ℂ H) (ρ : H →L[ℂ] H) (U V : H ≃ₗᵢ[ℂ] H) :=
  ∑' j, ⟪C j,U (ρ (V.symm (C j)))⟫

/-- The second unitary acts by its actual inverse (equivalently its adjoint).
All diagonal series are absolutely summable, even for unequal sources. -/
theorem trace_formula (B : HilbertBasis ι ℂ H) {ρ : H →L[ℂ] H} (h : Normalized B ρ)
    (C : HilbertBasis κ ℂ H) (U V : H ≃ₗᵢ[ℂ] H) :
    HasSum (fun j => ⟪C j,U (ρ (V.symm (C j)))⟫)
      (∑' i, ⟪V ((CFC.sqrt ρ) (B i)),U ((CFC.sqrt ρ) (B i))⟫) := by
  apply (rotated_trace B C _ (root_weights B h) U V).congr_fun
  intro j
  have he := (ExpandedHilbertSchmidt.positive_square_root ρ h.1).2.1
  rw [←ContinuousLinearMap.comp_apply,he]

theorem trace_intrinsic (B : HilbertBasis ι ℂ H) {ρ : H →L[ℂ] H} (h : Normalized B ρ)
    (C : HilbertBasis κ ℂ H) (U V : H ≃ₗᵢ[ℂ] H) :
    Summable (fun j => ‖⟪C j,U (ρ (V.symm (C j)))⟫‖) ∧ Z C ρ U V = Z B ρ U V := by
  exact ⟨(trace_formula B h C U V).summable.norm,
    (trace_formula B h C U V).tsum_eq.trans (trace_formula B h B U V).tsum_eq.symm⟩

theorem normalization (B : HilbertBasis ι ℂ H) {ρ : H →L[ℂ] H} (h : Normalized B ρ)
    (C : HilbertBasis κ ℂ H) (U : H ≃ₗᵢ[ℂ] H) :
    Z C ρ U U = 1 := by
  unfold Z
  rw [(trace_formula B h C U U).tsum_eq]
  have hk : HasSum (fun i => ⟪U ((CFC.sqrt ρ) (B i)),U ((CFC.sqrt ρ) (B i))⟫) ((1:ℝ):ℂ) := by
    apply (Complex.hasSum_ofReal.mpr (root_weights B h)).congr_fun
    intro i
    rw [U.inner_map_map,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  rw [hk.tsum_eq,Complex.ofReal_one]

end UV.GTContour
