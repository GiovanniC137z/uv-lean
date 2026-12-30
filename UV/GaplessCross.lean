import UV.GaplessCompression

/-! Polarization of the quadratic minimum removes the kernel corner, including cross terms in a degenerate zero eigenspace. -/

noncomputable section
open Real Set Filter MeasureTheory
open Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
namespace UV.VariationFinish
variable {ι : Type*} [Fintype ι] [DecidableEq ι]



variable {A : ℝ → MatrixC ι} {V : MatrixC ι} {t : ℝ}

theorem compression_zero (ha : HasDerivAt A V t)
    (hc : ∀ᶠ z in 𝓝 t, SpectralLower (A z) 0)
    (x y : ι → ℂ) (hx : A t *ᵥ x = 0) (hy : A t *ᵥ y = 0) :
    star x ⬝ᵥ (V *ᵥ y) = 0 := by
  have he (z : ℂ) :
      z*(star x ⬝ᵥ (V *ᵥ y)) + conj z*(star y ⬝ᵥ (V *ᵥ x)) = 0 := by
    have e := zero_form ha hc (x + z • y)
      (by rw [mulVec_add,mulVec_smul,hx,hy,smul_zero,zero_add])
    rw [star_add,star_smul,mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,
      mulVec_smul,smul_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_smul,
      zero_form ha hc _ hx,zero_form ha hc _ hy] at e
    simpa [Complex.star_def] using e
  have h1 := he 1
  have h2 := he Complex.I
  rw [map_one,one_mul,one_mul] at h1
  rw [Complex.conj_I,neg_mul,← sub_eq_add_neg,← mul_sub,mul_eq_zero] at h2
  have h3 := sub_eq_zero.mp (h2.resolve_left Complex.I_ne_zero)
  linear_combination (h1 + h3)/2

theorem corner_zero (ha : HasDerivAt A V t)
    (hc : ∀ᶠ z in 𝓝 t, SpectralLower (A z) 0)
    {y : ι → ℝ} (hd : A t=diag y)
    {i j : ι} (hi : y i=0) (hj : y j=0) : V i j=0 := by
  have h (k : ι) (hk : y k=0) : A t *ᵥ Pi.single k 1 = 0 := by
    ext r
    rw [hd,diag,mulVec_diagonal]
    by_cases hr : r=k <;> simp [hr,hk]
  have he : star (Pi.single i 1 : ι → ℂ) = Pi.single i 1 := by
    ext1 k
    by_cases e : k=i
    · subst k
      simp
    simp [e]
  simpa [he] using compression_zero ha hc _ _ (h i hi) (h j hj)

end UV.VariationFinish
