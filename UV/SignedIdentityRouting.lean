import UV.PositiveMatrixGaussian
import UV.WeightedRoutingSpectralBound

/-! The routing constants are exactly one for a signed identity chord
minor, as asserted next to the explicit chord bounds. -/
noncomputable section
open Real Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace UV

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem signedIdentity_transpose_mul (ε : J → ℝ) (hε : ∀ j, ε j ^ 2 = 1) :
    (Matrix.diagonal ε).transpose * Matrix.diagonal ε = (1 : Matrix J J ℝ) := by
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  have he : (fun j => ε j * ε j) = (fun _ : J => (1 : ℝ)) :=
    funext fun j => by simpa only [pow_two] using hε j
  rw [he, Matrix.diagonal_one]

theorem orthogonal_matrix_norm_action (A : Matrix J J ℝ)
    (hA : A.transpose * A = 1) (x : EuclideanSpace ℝ J) :
    ‖(Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A x‖ = ‖x‖ := by
  have h := real_matrix_factor_norm_sq A x
  rw [hA, map_one, ContinuousLinearMap.one_apply, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem orthogonal_matrix_abs_det (A : Matrix J J ℝ)
    (hA : A.transpose * A = 1) : |A.det| = 1 := by
  have h := congrArg Matrix.det hA
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs]
  nlinarith

theorem orthogonal_matrix_smallest_singularValue [Nonempty J]
    (A : Matrix J J ℝ) (hA : A.transpose * A = 1) :
    routingSmallestSingularValue A = 1 := by
  obtain ⟨x, hx, hs⟩ := routingSmallestSingularValue_attained A
  rw [hs, orthogonal_matrix_norm_action A hA x, hx]

/-- The two routing constants printed in the source both equal one in
a signed identity chord basis. -/
theorem signedIdentity_routing_constants [Nonempty J]
    (ε : J → ℝ) (hε : ∀ j, ε j ^ 2 = 1) :
    |(Matrix.diagonal ε).det| = 1 ∧
      routingSmallestSingularValue (Matrix.diagonal ε) = 1 :=
  ⟨orthogonal_matrix_abs_det _ (signedIdentity_transpose_mul ε hε),
    orthogonal_matrix_smallest_singularValue _ (signedIdentity_transpose_mul ε hε)⟩

end UV
