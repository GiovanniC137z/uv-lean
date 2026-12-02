import UV.PhysicalResidue
import UV.WardGrowth

/-! The physical unitarity algebra in `eq:physical-unitarity-identity`,
its normalizable-state optical consequence and complete Hilbert-basis
resolution, and the positive-matrix truncation example after the OS
completion assumption. These results do not construct a scattering theory. -/

noncomputable section
open Matrix
open scoped InnerProductSpace ComplexConjugate

namespace UV

theorem physical_scattering_star_product {A : Type*} [Ring A] [Algebra ℂ A]
    [StarRing A] [StarModule ℂ A] (T : A) :
    star (1 + Complex.I • T) * (1 + Complex.I • T) =
      1 + Complex.I • (T - star T) + star T * T := by
  simp only [star_add, star_one, star_smul, Complex.star_def, Complex.conj_I,
    add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  module

/-- Unitarity is the source premise; the transition-operator identity is
derived by expanding S = 1 + i T with the physical adjoint. -/
theorem physical_unitarity_identity {A : Type*} [Ring A] [Algebra ℂ A]
    [StarRing A] [StarModule ℂ A] (T : A)
    (hunit : star (1 + Complex.I • T) * (1 + Complex.I • T) = 1) :
    (-Complex.I) • (T - star T) = star T * T := by
  rw [physical_scattering_star_product] at hunit
  have hz : Complex.I • (T - star T) + star T * T = 0 := by
    apply add_left_cancel (a := (1 : A))
    simpa only [← add_assoc, add_zero] using hunit
  calc
    (-Complex.I) • (T - star T) = -(Complex.I • (T - star T)) := neg_smul _ _
    _ = star T * T := (eq_neg_of_add_eq_zero_right hz).symm

/-- The normalizable-state optical identity follows from operator unitarity.
No scalar reality operation is substituted for the physical Hilbert adjoint. -/
theorem physical_optical_wavepacket {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H)
    (hunit : star (1 + Complex.I • T) * (1 + Complex.I • T) = 1) (v : H) :
    2 * (⟪v, T v⟫_ℂ).im = ‖T v‖ ^ 2 := by
  have h := congrArg (fun A : H →L[ℂ] H => (⟪v, A v⟫_ℂ).re)
    (physical_unitarity_identity T hunit)
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
    inner_smul_right, inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K] at h
  have hs : (⟪T v, v⟫_ℂ).im = -(⟪v, T v⟫_ℂ).im := by
    simpa using (inner_im_symm (𝕜 := ℂ) (T v) v)
  simp [hs] at h
  have hn : ((‖T v‖ : ℂ) ^ 2).re = ‖T v‖ ^ 2 := by
    norm_cast
  rw [hn] at h
  linarith

/-- A complete Hilbert resolution gives a genuine convergent sum of squared
transition amplitudes. Distributional momentum normalization is separate. -/
theorem physical_optical_complete_resolution {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    (T : H →L[ℂ] H)
    (hunit : star (1 + Complex.I • T) * (1 + Complex.I • T) = 1) (v : H) :
    HasSum (fun i => ‖⟪b i, T v⟫_ℂ‖ ^ 2) (2 * (⟪v, T v⟫_ℂ).im) := by
  have h := Complex.hasSum_re (b.hasSum_inner_mul_inner (T v) (T v))
  rw [physical_optical_wavepacket T hunit v]
  have hp (i : ι) : (⟪T v, b i⟫_ℂ * ⟪b i, T v⟫_ℂ).re = ‖⟪b i, T v⟫_ℂ‖ ^ 2 := by
    rw [← inner_conj_symm (T v) (b i), mul_comm, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hn : (⟪T v, T v⟫_ℂ).re = ‖T v‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  simpa only [hp, hn] using h

def positiveQuadraticMatrix (g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, g; g, g ^ 2]

def firstOrderTruncatedMatrix (g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, g; g, 0]

theorem positiveQuadraticMatrix_posSemidef (g : ℝ) :
    (positiveQuadraticMatrix g).PosSemidef := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [positiveQuadraticMatrix, Matrix.conjTranspose_apply]
  · intro x
    simp [positiveQuadraticMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0 + g * x 1)]

theorem firstOrderTruncatedMatrix_det (g : ℝ) :
    (firstOrderTruncatedMatrix g).det = -g ^ 2 := by
  simp [firstOrderTruncatedMatrix, Matrix.det_fin_two, sq]

theorem firstOrderTruncatedMatrix_not_posSemidef {g : ℝ} (hg : g ≠ 0) :
    ¬ (firstOrderTruncatedMatrix g).PosSemidef := by
  intro h
  have hdet := h.det_nonneg
  rw [firstOrderTruncatedMatrix_det] at hdet
  nlinarith [sq_pos_of_ne_zero hg]

/-- A common imaginary constant preserves a boundary jump but changes the
imaginary part. Hermitian analyticity is a separate optical-theorem premise. -/
theorem imaginary_addition_preserves_jump (upper lower : ℂ) (a : ℝ) :
    (upper + Complex.I * a) - (lower + Complex.I * a) = upper - lower ∧
      (upper + Complex.I * a).im = upper.im + a := by
  constructor
  · ring
  · simp

end UV
