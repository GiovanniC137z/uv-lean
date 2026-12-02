import UV.WeightedQuadraticCompletion
import UV.GeneralRadialGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Actual positive-matrix Gaussian normalization. The factorization is
constructed from the spectral theorem and the Jacobian is the determinant of
an explicit continuous linear equivalence. -/
noncomputable section
open MeasureTheory Set Real Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace UV

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- A positive real matrix has an actual invertible square factor. -/
theorem positive_real_matrix_factor (A : Matrix J J ℝ) (hA : A.PosDef) :
    ∃ B : Matrix J J ℝ, B.det ≠ 0 ∧ A = B.transpose * B := by
  let U : Matrix J J ℝ := hA.isHermitian.eigenvectorUnitary
  let D : Matrix J J ℝ := Matrix.diagonal (fun j => sqrt (hA.isHermitian.eigenvalues j))
  let B := D * U.transpose
  have hD : D.transpose * D = Matrix.diagonal hA.isHermitian.eigenvalues := by
    unfold D
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext j
    exact Real.mul_self_sqrt (hA.eigenvalues_pos j).le
  have hspec : A = U * Matrix.diagonal hA.isHermitian.eigenvalues * U.transpose := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hA.isHermitian.spectral_theorem
  have hB : A = B.transpose * B := by
    dsimp only [B]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      A = U * (D.transpose * D) * U.transpose := by rw [hD]; exact hspec
      _ = U * D.transpose * (D * U.transpose) := by simp only [Matrix.mul_assoc]
  refine ⟨B, ?_, hB⟩
  have hd : A.det = B.det ^ 2 := by rw [hB, Matrix.det_mul, Matrix.det_transpose]; ring
  intro hz
  have hp := hA.det_pos
  rw [hd, hz] at hp
  norm_num at hp

/-- The actual Euclidean coordinate map of an invertible real matrix. -/
def realMatrixEuclideanEquiv (B : Matrix J J ℝ) (hB : B.det ≠ 0) :
    EuclideanSpace ℝ J ≃L[ℝ] EuclideanSpace ℝ J :=
  ContinuousLinearEquiv.equivOfInverse
    ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) B)
    ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) B⁻¹)
    (fun x => by
      rw [← ContinuousLinearMap.mul_apply, ← map_mul,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB)]
      simp)
    (fun x => by
      rw [← ContinuousLinearMap.mul_apply, ← map_mul,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB)]
      simp)

theorem realMatrixEuclideanEquiv_apply (B : Matrix J J ℝ) (hB : B.det ≠ 0)
    (x : EuclideanSpace ℝ J) :
    realMatrixEuclideanEquiv B hB x = (Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) B x := rfl

theorem realMatrixEuclideanEquiv_det (B : Matrix J J ℝ) (hB : B.det ≠ 0) :
    LinearMap.det (realMatrixEuclideanEquiv B hB).toLinearMap = B.det := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun J ℝ).toBasis]
  change (LinearMap.toMatrix (EuclideanSpace.basisFun J ℝ).toBasis
    (EuclideanSpace.basisFun J ℝ).toBasis (Matrix.toEuclideanLin B)).det = B.det
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

theorem real_matrix_factor_norm_sq (B : Matrix J J ℝ) (x : EuclideanSpace ℝ J) :
    ‖(Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) B x‖ ^ 2 =
      inner ℝ x ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) (B.transpose * B) x) := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.ofLp_toEuclideanCLM, star_trivial]
  rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose]

theorem real_matrix_factor_inverse_norm_sq (A B : Matrix J J ℝ)
    (hfactor : A = B.transpose * B) : ‖B⁻¹‖ ^ 2 = ‖A⁻¹‖ := by
  rw [hfactor, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv]
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
    CStarRing.norm_self_mul_star]
  ring

/-- Exact determinant-normalized Gaussian in every positive finite
dimension, with an arbitrary real center. -/
theorem positive_real_matrix_gaussian_integral [Nonempty J]
    (A : Matrix J J ℝ) (hA : A.PosDef) (μ : EuclideanSpace ℝ J) :
    (∫ x : EuclideanSpace ℝ J,
      exp (-inner ℝ (x + μ) ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A (x + μ)))) =
      π ^ ((Fintype.card J : ℝ) / 2) / sqrt A.det := by
  obtain ⟨B, hB, hfactor⟩ := positive_real_matrix_factor A hA
  let e := realMatrixEuclideanEquiv B hB
  have he (x : EuclideanSpace ℝ J) :
      inner ℝ (x + μ) ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A (x + μ)) =
        ‖e x + e μ‖ ^ 2 := by
    rw [← map_add]
    exact hfactor ▸ (real_matrix_factor_norm_sq B (x + μ)).symm
  simp_rw [he]
  rw [routing_integral volume e (e μ) (fun y => exp (-‖y‖ ^ 2)),
    realMatrixEuclideanEquiv_det]
  have hbase : (∫ y : EuclideanSpace ℝ J, exp (-‖y‖ ^ 2)) =
      π ^ ((Fintype.card J : ℝ) / 2) := by
    have h := finite_dimensional_radial_gaussian_integral
      (E := EuclideanSpace ℝ J) (d := 0) (b := 1) (by norm_num) (by norm_num)
    simp only [Real.rpow_zero, one_mul, Real.one_rpow, mul_one, add_zero,
      finrank_euclideanSpace] at h
    rw [mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos (by positivity)).ne'] at h
    simpa only [neg_one_mul] using h
  rw [hbase]
  have hd : A.det = B.det ^ 2 := by rw [hfactor, Matrix.det_mul, Matrix.det_transpose]; ring
  rw [hd, Real.sqrt_sq_eq_abs, abs_inv]
  ring

end UV
