import UV.WeightedBasisMixture
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! The source's Euclidean operator inverse-norm estimate from an actual
selected minor and its variational smallest singular value. -/
noncomputable section
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Matrix Set Metric

namespace UV

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Smallest singular value in the actual Euclidean norm. -/
def routingSmallestSingularValue (A : Matrix J J ℝ) : ℝ :=
  sInf ((fun x : EuclideanSpace ℝ J => ‖(Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A x‖) '' sphere 0 1)

omit [Fintype I] [DecidableEq I] in
theorem routingSmallestSingularValue_attained [Nonempty J] (A : Matrix J J ℝ) :
    ∃ x : EuclideanSpace ℝ J, ‖x‖ = 1 ∧
      routingSmallestSingularValue A = ‖(Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A x‖ := by
  have hc : Continuous (fun x : EuclideanSpace ℝ J => ‖(Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A x‖) :=
    ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A).continuous.norm
  obtain ⟨x, hx, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ J) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  refine ⟨x, by simpa using hx, le_antisymm ?_ ?_⟩
  · exact csInf_le ⟨0, fun _ ⟨y, _, hy⟩ => hy ▸ norm_nonneg _⟩ ⟨x, hx, rfl⟩
  · exact le_csInf ⟨_, x, hx, rfl⟩ fun _ ⟨y, hy, he⟩ => he ▸ hmin hy

omit [Fintype I] [DecidableEq I] in
theorem routingSmallestSingularValue_lower (A : Matrix J J ℝ) (x : EuclideanSpace ℝ J) :
    routingSmallestSingularValue A * ‖x‖ ≤ ‖(Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : EuclideanSpace ℝ J := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hnx.ne']
  have hs : routingSmallestSingularValue A ≤ ‖(Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A u‖ :=
    csInf_le ⟨0, fun _ ⟨y, _, hy⟩ => hy ▸ norm_nonneg _⟩
      ⟨u, by simpa using hu, rfl⟩
  have hm := mul_le_mul_of_nonneg_right hs hnx.le
  simpa [u, map_smul, norm_smul, mul_assoc, mul_left_comm, mul_comm, hnx.ne'] using hm

omit [Fintype I] [DecidableEq I] in
theorem routingSmallestSingularValue_pos [Nonempty J] (A : Matrix J J ℝ)
    (hA : A.det ≠ 0) : 0 < routingSmallestSingularValue A := by
  obtain ⟨x, hx, hs⟩ := routingSmallestSingularValue_attained A
  rw [hs]
  apply norm_pos_iff.mpr
  intro hz
  have hcomp : (Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A⁻¹ ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A x) = x := by
    rw [← ContinuousLinearMap.mul_apply, ← map_mul,
      Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)]
    simp
  rw [hz, map_zero] at hcomp
  have := congrArg norm hcomp
  simp [hx] at this

/-- The actual weighted quadratic form dominates the chosen minor's squared
Euclidean norm, with no unselected-line lower width assumption. -/
theorem weightedRoutingGram_selected_quadratic (C : Matrix I J ℝ) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (s : RoutingRowSet I J) {t : ℝ}
    (ht : ∀ i ∈ s.1, t ≤ w i) (x : EuclideanSpace ℝ J) :
    t * ‖(Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) (routingBasisMatrix C s) x‖ ^ 2 ≤
      inner ℝ x ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) (weightedRoutingGram C w) x) := by
  have he : inner ℝ x ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) (weightedRoutingGram C w) x) =
      ∑ i, w i * (C *ᵥ WithLp.ofLp x) i ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
    simp only [star_trivial]
    rw [dotProduct_comm, weightedRoutingGram_quadratic]
  have hn : ‖(Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) (routingBasisMatrix C s) x‖ ^ 2 =
      ∑ i ∈ s.1, (C *ᵥ WithLp.ofLp x) i ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    have hpoint (j : J) : ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) (routingBasisMatrix C s) x) j =
        (C *ᵥ WithLp.ofLp x) (routingRowEnum s j).1 := rfl
    simp_rw [hpoint]
    rw [(routingRowEnum s).sum_comp (fun i => (C *ᵥ WithLp.ofLp x) i.1 ^ 2)]
    exact Finset.sum_coe_sort s.1 (fun i => (C *ᵥ WithLp.ofLp x) i ^ 2)
  rw [he, hn, Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ s.1, w i * (C *ᵥ WithLp.ofLp x) i ^ 2 :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (ht i hi) (sq_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => mul_nonneg (hw i) (sq_nonneg _)

/-- A selected-minor singular value gives the literal spectral lower bound
on the Gram action. -/
theorem weightedRoutingGram_action_lower [Nonempty J]
    (C : Matrix I J ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s : RoutingRowSet I J) (hs : (routingBasisMatrix C s).det ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) (htw : ∀ i ∈ s.1, t ≤ w i)
    (x : EuclideanSpace ℝ J) :
    (t * routingSmallestSingularValue (routingBasisMatrix C s) ^ 2) * ‖x‖ ≤
      ‖(Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) (weightedRoutingGram C w) x‖ := by
  have hσ := routingSmallestSingularValue_pos (routingBasisMatrix C s) hs
  have hlow := routingSmallestSingularValue_lower (routingBasisMatrix C s) x
  have hsquare : routingSmallestSingularValue (routingBasisMatrix C s) ^ 2 * ‖x‖ ^ 2 ≤
      ‖(Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) (routingBasisMatrix C s) x‖ ^ 2 := by
    have hh := (sq_le_sq₀ (mul_nonneg hσ.le (norm_nonneg x)) (norm_nonneg _)).mpr hlow
    simpa only [mul_pow] using hh
  have hq := weightedRoutingGram_selected_quadratic C w hw s htw x
  have hcs := real_inner_le_norm x ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) (weightedRoutingGram C w) x)
  have hs := mul_le_mul_of_nonneg_left hsquare ht
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    nlinarith

/-- The inverse bound in the actual spectral operator norm. The source
minimum width can be substituted for any positive common selected width. -/
theorem weightedRoutingGram_inverse_norm_le [Nonempty J]
    (C : Matrix I J ℝ) (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (hC : Function.Injective C.mulVec)
    (s : RoutingRowSet I J) (hs : (routingBasisMatrix C s).det ≠ 0)
    {t : ℝ} (ht : 0 < t) (htw : ∀ i ∈ s.1, t ≤ w i) :
    ‖(weightedRoutingGram C w)⁻¹‖ ≤
      (routingSmallestSingularValue (routingBasisMatrix C s))⁻¹ ^ 2 / t := by
  have hdet := (weightedRoutingGram_det_pos C w hw hC).ne'
  have hσ := routingSmallestSingularValue_pos (routingBasisMatrix C s) hs
  have hd : 0 < t * routingSmallestSingularValue (routingBasisMatrix C s) ^ 2 := by positivity
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hlow := weightedRoutingGram_action_lower C w (fun i => (hw i).le) s hs ht.le htw
    ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) (weightedRoutingGram C w)⁻¹ x)
  have he : (Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) (weightedRoutingGram C w)
      ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) (weightedRoutingGram C w)⁻¹ x) = x := by
    rw [← ContinuousLinearMap.mul_apply, ← map_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
    simp
  rw [he] at hlow
  have hdiv : ‖(Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) (weightedRoutingGram C w)⁻¹ x‖ ≤
      ‖x‖ / (t * routingSmallestSingularValue (routingBasisMatrix C s) ^ 2) :=
    (le_div_iff₀ hd).mpr (by simpa only [mul_comm] using hlow)
  convert hdiv using 1
  field_simp

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem routingRowSet_nonempty [Nonempty J] (s : RoutingRowSet I J) : s.1.Nonempty := by
  apply Finset.card_pos.mp
  rw [s.2]
  exact Fintype.card_pos

def routingMinimumWidth [Nonempty J] (w : I → ℝ) (s : RoutingRowSet I J) : ℝ :=
  s.1.inf' (routingRowSet_nonempty s) w

/-- The literal inverse-norm display, with the actual minimum of selected
widths and actual variational smallest singular value. -/
theorem weightedRoutingGram_chord_inverse_bound [Nonempty J]
    (C : Matrix I J ℝ) (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (hC : Function.Injective C.mulVec)
    (s : RoutingRowSet I J) (hs : (routingBasisMatrix C s).det ≠ 0) :
    ‖(weightedRoutingGram C w)⁻¹‖ ≤
      (routingSmallestSingularValue (routingBasisMatrix C s))⁻¹ ^ 2 /
        routingMinimumWidth w s := by
  apply weightedRoutingGram_inverse_norm_le C w hw hC s hs
  · exact (Finset.lt_inf'_iff (routingRowSet_nonempty s)).mpr fun i _ => hw i
  · intro i hi
    exact Finset.inf'_le w hi

end UV
