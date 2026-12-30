import UV.VariationFinish
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Vary a nonnegative square root through a gapless point. If a two-sided matrix derivative exists then its compression to the zero eigenspace vanishes. -/

noncomputable section
open Real Set Filter MeasureTheory
open Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
namespace UV.VariationFinish
variable {ι : Type*} [Fintype ι] [DecidableEq ι]



theorem SpectralLower.positive {A : MatrixC ι} (h : SpectralLower A 0) :
    A.PosSemidef := by
  obtain ⟨U,x,e,hx⟩ := h
  have hp : (diag x).PosSemidef :=
    PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr ⟨hx i,rfl⟩)
  have h := hp.mul_mul_conjTranspose_same U.val
  rw [← e,Matrix.mul_assoc,← Matrix.star_eq_conjTranspose] at h
  have he : U.val * star U.val = 1 := U.property.2
  rwa [he,mul_one] at h

def quadratic (x : ι → ℂ) : MatrixC ι →ₗ[ℝ] ℂ where
  toFun A := star x ⬝ᵥ (A *ᵥ x)
  map_add' A B := by rw [Matrix.add_mulVec,dotProduct_add]
  map_smul' c A := by simp only [Matrix.smul_mulVec,dotProduct_smul,RingHom.id_apply]

theorem zero_nonnegative_derivative {p : ℝ → ℂ} {q : ℂ} {t : ℝ}
    (hp : HasDerivAt p q t) (h : ∀ᶠ u in 𝓝 t, 0 ≤ p u) (e : p t = 0) :
    q=0 := by
  have hr : IsLocalMin (fun u => (p u).re) t := by
    filter_upwards [h] with u hu
    simpa only [e,Complex.zero_re] using (Complex.nonneg_iff.mp hu).1
  have hi : IsLocalMin (fun u => (p u).im) t := by
    filter_upwards [h] with u hu
    simp only [e,Complex.zero_im,←(Complex.nonneg_iff.mp hu).2,le_refl]
  exact Complex.ext
    (hr.hasDerivAt_eq_zero (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hp))
    (hi.hasDerivAt_eq_zero (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hp))

theorem zero_form {A : ℝ → MatrixC ι} {V : MatrixC ι} {t : ℝ}
    (ha : HasDerivAt A V t) (hc : ∀ᶠ z in 𝓝 t, SpectralLower (A z) 0)
    (x : ι → ℂ) (hx : A t *ᵥ x = 0) :
    star x ⬝ᵥ (V *ᵥ x) = 0 := by
  have h := (quadratic x).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ha
  apply zero_nonnegative_derivative h
  · exact hc.mono (fun _ h => h.positive.2 x)
  change star x ⬝ᵥ (A t *ᵥ x) = 0
  rw [hx,dotProduct_zero]

end UV.VariationFinish
