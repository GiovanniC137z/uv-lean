import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ByContra

/-! Bounded positive incoming densities are allowed before an actual
Hilbert--Schmidt collar. Adjoint Parseval proves the right ideal bound;
the positive square root of the incoming operator is constructed by CFC.
The resulting diagonal trace is finite and strictly positive when the
collar is injective and the incoming density is nonzero. -/

noncomputable section
open scoped ENNReal InnerProductSpace

namespace UV.ExpandedHilbertSchmidt

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem basis_norm_squares (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun j => ‖⟪b j, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply,
    LinearIsometryEquiv.norm_map] using
    lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (b.repr x)

theorem adjoint_columns_bound (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    (A : H →L[ℂ] H) (hA : Summable (fun i => ‖A (b i)‖ ^ 2)) :
    Summable (fun j => ‖A.adjoint (c j)‖ ^ 2) ∧
      (∑' j, ‖A.adjoint (c j)‖ ^ 2) ≤ ∑' i, ‖A (b i)‖ ^ 2 := by
  let v := fun j i => ‖⟪c j, A (b i)⟫_ℂ‖ ^ 2
  have hi (j : κ) : HasSum (v j) (‖A.adjoint (c j)‖ ^ 2) := by
    convert basis_norm_squares b (A.adjoint (c j)) using 1
    funext i
    dsimp [v]
    rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
  have hfin (S : Finset κ) :
      (∑ j ∈ S, ‖A.adjoint (c j)‖ ^ 2) ≤ ∑' i, ‖A (b i)‖ ^ 2 := by
    simp_rw [← (hi _).tsum_eq]
    rw [← Summable.tsum_finsetSum (s := S) (fun j _ => (hi j).summable)]
    exact (summable_sum (fun j _ => (hi j).summable)).tsum_le_tsum
      (fun i => c.orthonormal.sum_inner_products_le (s := S) (A (b i))) hA
  have hs := summable_of_sum_le (fun j => sq_nonneg ‖A.adjoint (c j)‖) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

theorem adjoint_columns_eq (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    (A : H →L[ℂ] H) (hA : Summable (fun i => ‖A (b i)‖ ^ 2)) :
    (∑' j, ‖A.adjoint (c j)‖ ^ 2) = ∑' i, ‖A (b i)‖ ^ 2 := by
  have h := adjoint_columns_bound b c A hA
  have h' := (adjoint_columns_bound c b A.adjoint h.1).2
  exact le_antisymm h.2 (by simpa only [ContinuousLinearMap.adjoint_adjoint] using h')

omit [CompleteSpace H] in
theorem left_comp_columns_bound (b : HilbertBasis ι ℂ H) (S A : H →L[ℂ] H)
    (hA : Summable (fun i => ‖A (b i)‖ ^ 2)) :
    Summable (fun i => ‖S (A (b i))‖ ^ 2) ∧
      (∑' i, ‖S (A (b i))‖ ^ 2) ≤ ‖S‖ ^ 2 * ∑' i, ‖A (b i)‖ ^ 2 := by
  have hle (i : ι) : ‖S (A (b i))‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖A (b i)‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm _) 2
  have hmajor := hA.mul_left (‖S‖ ^ 2)
  have hs := Summable.of_nonneg_of_le (fun i => sq_nonneg ‖S (A (b i))‖) hle hmajor
  refine ⟨hs, ?_⟩
  rw [← hA.tsum_mul_left]
  exact hs.tsum_le_tsum hle hmajor

theorem right_comp_columns_bound (b : HilbertBasis ι ℂ H) (A S : H →L[ℂ] H)
    (hA : Summable (fun i => ‖A (b i)‖ ^ 2)) :
    Summable (fun i => ‖A (S (b i))‖ ^ 2) ∧
      (∑' i, ‖A (S (b i))‖ ^ 2) ≤ ‖S‖ ^ 2 * ∑' i, ‖A (b i)‖ ^ 2 := by
  have hA' := (adjoint_columns_bound b b A hA).1
  have hprod := left_comp_columns_bound b S.adjoint A.adjoint hA'
  have hprod' : Summable (fun i => ‖(A.comp S).adjoint (b i)‖ ^ 2) := by
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply] using hprod.1
  have hs : Summable (fun i => ‖A (S (b i))‖ ^ 2) := by
    simpa only [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply] using
      (adjoint_columns_bound b b (A.comp S).adjoint hprod').1
  refine ⟨hs, ?_⟩
  calc
    _ = ∑' i, ‖(A.comp S).adjoint (b i)‖ ^ 2 :=
      (adjoint_columns_eq b b (A.comp S) hs).symm
    _ ≤ ‖S.adjoint‖ ^ 2 * ∑' i, ‖A.adjoint (b i)‖ ^ 2 := by
      simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply] using hprod.2
    _ = _ := by rw [LinearIsometryEquiv.norm_map, adjoint_columns_eq b b A hA]

theorem right_comp_columns_pos (b : HilbertBasis ι ℂ H) (A S : H →L[ℂ] H)
    (hA : Summable (fun i => ‖A (b i)‖ ^ 2)) (hS : S ≠ 0)
    (hAI : Function.Injective A) : 0 < ∑' i, ‖A (S (b i))‖ ^ 2 := by
  have hs := (right_comp_columns_bound b A S hA).1
  have hnon : ∃ i, S (b i) ≠ 0 := by
    by_contra! hz
    apply hS
    ext x
    have h := (b.hasSum_repr x).mapL S
    have hz' : HasSum (fun _ : ι => (0 : H)) (S x) := by
      simpa only [map_smul, hz, smul_zero] using h
    exact hz'.unique hasSum_zero
  obtain ⟨i, hi⟩ := hnon
  have hn : A (S (b i)) ≠ 0 := fun h => hi (hAI (h.trans A.map_zero.symm))
  exact (sq_pos_of_pos (norm_pos_iff.mpr hn)).trans_le
    (hs.le_tsum i (fun j _ => sq_nonneg ‖A (S (b j))‖))

theorem positive_square_root (D : H →L[ℂ] H) (hD : D.IsPositive) :
    (CFC.sqrt D).adjoint = CFC.sqrt D ∧
      (CFC.sqrt D).comp (CFC.sqrt D).adjoint = D ∧
      ‖CFC.sqrt D‖ ^ 2 = ‖D‖ := by
  have hS : (CFC.sqrt D).IsPositive :=
    (ContinuousLinearMap.nonneg_iff_isPositive _).mp (CFC.sqrt_nonneg D)
  have hstar : (CFC.sqrt D).adjoint = CFC.sqrt D := hS.isSelfAdjoint
  have hsq : (CFC.sqrt D).comp (CFC.sqrt D) = D :=
    CFC.sqrt_mul_sqrt_self D ((ContinuousLinearMap.nonneg_iff_isPositive D).mpr hD)
  have hn := ContinuousLinearMap.norm_adjoint_comp_self (CFC.sqrt D)
  rw [hstar, hsq] at hn
  exact ⟨hstar, by rw [hstar, hsq], by simpa only [pow_two] using hn.symm⟩

/-- The genuine prepared positive operator, with an arbitrary bounded
positive incoming operator. Its diagonal trace is finite and positive,
and the upper bound uses the incoming operator norm. -/
theorem bounded_positive_density (b : HilbertBasis ι ℂ H) (A D : H →L[ℂ] H)
    (hA : Summable (fun i => ‖A (b i)‖ ^ 2))
    (hAI : Function.Injective A) (hD : D.IsPositive) (hDn : D ≠ 0) :
    (A.comp (D.comp A.adjoint)).IsPositive ∧
      Summable (fun i => (⟪A (D (A.adjoint (b i))), b i⟫_ℂ).re) ∧
      0 < (∑' i, (⟪A (D (A.adjoint (b i))), b i⟫_ℂ).re) ∧
      (∑' i, (⟪A (D (A.adjoint (b i))), b i⟫_ℂ).re) ≤
        ‖D‖ * ∑' i, ‖A (b i)‖ ^ 2 := by
  let S := CFC.sqrt D
  let T := A.comp S
  obtain ⟨hstar, hsq, hnorm⟩ := positive_square_root D hD
  have hS : S ≠ 0 := by
    intro hz
    apply hDn
    rw [show D = S.comp S.adjoint from hsq.symm, hz]
    simp
  have hT := right_comp_columns_bound b A S hA
  have hAT := adjoint_columns_bound b b T hT.1
  have hDfac : A.comp (D.comp A.adjoint) = T.comp T.adjoint := by
    dsimp only [T]
    rw [ContinuousLinearMap.adjoint_comp]
    ext x
    change A (D (A.adjoint x)) = A (S (S.adjoint (A.adjoint x)))
    exact congrArg A (congrArg (fun R : H →L[ℂ] H => R (A.adjoint x)) hsq).symm
  have hdiag (i : ι) : (⟪A (D (A.adjoint (b i))), b i⟫_ℂ).re =
      ‖T.adjoint (b i)‖ ^ 2 := by
    have h := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left T.adjoint (b i)
    rw [ContinuousLinearMap.adjoint_adjoint, ← hDfac] at h
    exact h.symm
  refine ⟨hD.conj_adjoint A, ?_, ?_, ?_⟩
  · simpa only [hdiag] using hAT.1
  · rw [show (fun i => (⟪A (D (A.adjoint (b i))), b i⟫_ℂ).re) =
        (fun i => ‖T.adjoint (b i)‖ ^ 2) from funext hdiag,
      adjoint_columns_eq b b T hT.1]
    exact right_comp_columns_pos b A S hA hS hAI
  · rw [show (fun i => (⟪A (D (A.adjoint (b i))), b i⟫_ℂ).re) =
        (fun i => ‖T.adjoint (b i)‖ ^ 2) from funext hdiag,
      adjoint_columns_eq b b T hT.1]
    simpa only [S, hnorm] using hT.2

end UV.ExpandedHilbertSchmidt
