import UV.PositiveMatrixGaussian

/-! The actual Euclidean block action of a matrix tensored with an identity.
These estimates retain the Euclidean operator norm used by the manuscript. -/
noncomputable section
open MeasureTheory Real Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator Kronecker

namespace UV

variable {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

def euclideanBlockSlice (x : EuclideanSpace ℝ (J × K)) (c : K) :
    EuclideanSpace ℝ J := WithLp.toLp 2 (fun j => x (j, c))

omit [DecidableEq J] [DecidableEq K] in
theorem euclideanBlockSlice_norm_sq (x : EuclideanSpace ℝ (J × K)) :
    ∑ c, ‖euclideanBlockSlice x c‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, euclideanBlockSlice, PiLp.toLp_apply,
    Real.norm_eq_abs, sq_abs]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem euclideanBlockSlice_matrix_action (A : Matrix J J ℝ)
    (x : EuclideanSpace ℝ (J × K)) (c : K) :
    euclideanBlockSlice ((Matrix.toEuclideanCLM (n := J × K) (𝕜 := ℝ))
        (A ⊗ₖ (1 : Matrix K K ℝ)) x) c =
      (Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A (euclideanBlockSlice x c) := by
  ext j
  change (∑ p : J × K, (A ⊗ₖ (1 : Matrix K K ℝ)) (j, c) p * x p) =
    ∑ i : J, A j i * x (i, c)
  rw [Fintype.sum_prod_type]
  simp [Matrix.one_apply, mul_ite]

theorem euclidean_matrix_kronecker_one_inner (A : Matrix J J ℝ)
    (x : EuclideanSpace ℝ (J × K)) :
    inner ℝ x ((Matrix.toEuclideanCLM (n := J × K) (𝕜 := ℝ))
        (A ⊗ₖ (1 : Matrix K K ℝ)) x) =
      ∑ c, inner ℝ (euclideanBlockSlice x c)
        ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A (euclideanBlockSlice x c)) := by
  have he (j : J) (c : K) :
      ((Matrix.toEuclideanCLM (n := J × K) (𝕜 := ℝ))
          (A ⊗ₖ (1 : Matrix K K ℝ)) x) (j, c) =
        ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A (euclideanBlockSlice x c)) j :=
    congrArg (fun v : EuclideanSpace ℝ J => v j)
      (euclideanBlockSlice_matrix_action A x c)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    Fintype.sum_prod_type, PiLp.ofLp_apply]
  simp_rw [he]
  rw [Finset.sum_comm]
  rfl

/-- Tensoring with a finite identity does not increase the Euclidean
operator norm. -/
theorem euclidean_matrix_kronecker_one_norm_le (A : Matrix J J ℝ) :
    ‖A ⊗ₖ (1 : Matrix K K ℝ)‖ ≤ ‖A‖ := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp
  rw [mul_pow, ← euclideanBlockSlice_norm_sq, ← euclideanBlockSlice_norm_sq x,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  rw [euclideanBlockSlice_matrix_action]
  have h := ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A).le_opNorm
    (euclideanBlockSlice x c)
  rw [← Matrix.cstar_norm_def] at h
  have hs := (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg A) (norm_nonneg _))).mpr h
  simpa only [mul_pow] using hs

theorem euclidean_matrix_kronecker_one_inverse_norm_le (A : Matrix J J ℝ) :
    ‖(A ⊗ₖ (1 : Matrix K K ℝ))⁻¹‖ ≤ ‖A⁻¹‖ := by
  rw [Matrix.inv_kronecker, inv_one]
  exact euclidean_matrix_kronecker_one_norm_le A⁻¹

/- The four-component extension of an actual positive matrix is positive. -/
omit [Fintype K] [DecidableEq K] in
theorem four_component_matrix_posDef (A : Matrix J J ℝ) (hA : A.PosDef) :
    (A ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ)).PosDef := by
  obtain ⟨B, hB, hfactor⟩ := positive_real_matrix_factor A hA
  let T := B ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ)
  have hT : T.det ≠ 0 := by
    dsimp only [T]
    change (Matrix.kronecker B (1 : Matrix (Fin 4) (Fin 4) ℝ)).det ≠ 0
    rw [four_dimensional_routing_det]
    exact pow_ne_zero _ hB
  have he : A ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ) = T.transpose * T := by
    dsimp only [T]
    rw [hfactor, ← Matrix.kroneckerMap_transpose]
    simpa using Matrix.mul_kronecker_mul B.transpose B
      (1 : Matrix (Fin 4) (Fin 4) ℝ) 1
  rw [he, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.conjTranspose_mul_self T
    (Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det T).mpr (isUnit_iff_ne_zero.mpr hT)))

omit [Fintype K] [DecidableEq K] in
theorem four_component_matrix_sqrt_det (A : Matrix J J ℝ) :
    sqrt (A ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ)).det = A.det ^ 2 := by
  change sqrt (Matrix.kronecker A (1 : Matrix (Fin 4) (Fin 4) ℝ)).det = A.det ^ 2
  rw [four_dimensional_routing_det, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul,
    sqrt_sq_eq_abs, abs_of_nonneg (sq_nonneg _)]

end UV
