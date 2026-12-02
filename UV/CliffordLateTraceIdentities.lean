import UV.CliffordContact
import UV.FixedTransfer

/-! Literal unnumbered Clifford identities used in the one-loop L2 and
large-radius arguments.  The propagators and gamma matrices are the actual
canonical four-component realization. -/
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Matrix Topology InnerProductSpace RealInnerProductSpace

namespace UV

theorem diracSlash_conjTranspose (k : DiracMomentum) :
    (diracSlash k)ᴴ = diracSlash k := by
  unfold diracSlash
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro μ _
  rw [Matrix.conjTranspose_smul, (euclideanGamma_isHermitian μ).eq]
  simp

theorem freeDiracNumerator_conjTranspose (m : ℝ) (k : DiracMomentum) :
    (freeDiracNumerator m k)ᴴ = freeDiracSymbol m k := by
  simp [freeDiracNumerator, freeDiracSymbol, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, diracSlash_conjTranspose]

theorem freeDiracPropagator_adjoint_mul (m : ℝ) (k : DiracMomentum) :
    (freeDiracPropagator m k)ᴴ * freeDiracPropagator m k =
      (((‖k‖ ^ 2 + m ^ 2)⁻¹ : ℝ) : ℂ) • (1 : DiracMatrix) := by
  unfold freeDiracPropagator
  rw [Matrix.conjTranspose_smul, freeDiracNumerator_conjTranspose,
    smul_mul_smul, freeDiracSymbol_mul_numerator, smul_smul]
  simp only [Complex.star_def, Complex.conj_inv, Complex.conj_ofReal, Complex.ofReal_inv]
  congr 1
  by_cases hd : ((‖k‖ ^ 2 + m ^ 2 : ℝ) : ℂ) = 0
  · simp [hd]
  · field_simp

/-- The exact source Frobenius trace, including the a.e.-irrelevant massless
zero where the totalized free rational expression is zero. -/
theorem radialDressedPropagator_adjoint_trace (F : ℝ → ℝ) (m : ℝ)
    (k : DiracMomentum) :
    Matrix.trace (((F (‖k‖ ^ 2) : ℂ) • freeDiracPropagator m k)ᴴ *
      ((F (‖k‖ ^ 2) : ℂ) • freeDiracPropagator m k)) =
      ((4 * F (‖k‖ ^ 2) ^ 2 / (‖k‖ ^ 2 + m ^ 2) : ℝ) : ℂ) := by
  rw [Matrix.conjTranspose_smul, smul_mul_smul, freeDiracPropagator_adjoint_mul,
    smul_smul, Matrix.trace_smul]
  simp only [Complex.star_def, Complex.conj_ofReal, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

set_option maxRecDepth 2000 in
set_option maxHeartbeats 4000000 in
theorem bareWardLine_diagonal_mixed_trace (m : ℝ) (k l : DiracMomentum)
    (μ : Fin 4) :
    Matrix.trace (bareWardLine m k μ * bareWardLine m l μ) =
      ((4 * (2 * k μ * l μ - ⟪k, l⟫_ℝ - m ^ 2) /
        ((‖k‖ ^ 2 + m ^ 2) * (‖l‖ ^ 2 + m ^ 2)) : ℝ) : ℂ) := by
  have hnum : Matrix.trace
      (((Complex.I • euclideanGamma μ) * freeDiracNumerator m k) *
        ((Complex.I • euclideanGamma μ) * freeDiracNumerator m l)) =
      ((4 * (2 * k μ * l μ - ⟪k, l⟫_ℝ - m ^ 2) : ℝ) : ℂ) := by
    rw [bareWardNumerator_eq_explicit, bareWardNumerator_eq_explicit,
      diracMomentum_inner]
    fin_cases μ <;> apply Complex.ext <;>
      simp [bareWardNumeratorExplicit, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fin.sum_univ_succ, pow_two,
        Complex.mul_re, Complex.mul_im] <;> ring
  have hline (q : DiracMomentum) : bareWardLine m q μ =
      ((‖q‖ ^ 2 + m ^ 2 : ℝ) : ℂ)⁻¹ •
        ((Complex.I • euclideanGamma μ) * freeDiracNumerator m q) := by
    simp only [bareWardLine, freeDiracPropagator, Matrix.mul_smul]
  rw [hline k, hline l, smul_mul_smul, Matrix.trace_smul, hnum]
  simp only [smul_eq_mul]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end UV
