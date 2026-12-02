import UV.EuclideanMatrixBlocks
import UV.PositiveMatrixPolynomialGaussian
import UV.WeightedBasisMixture

/-! The four-dimensional loop Gaussian with the actual weighted routing,
inverse-defined affine shift, nonnegative Schur remainder and polynomial
numerator. -/
noncomputable section
open MeasureTheory Set Real Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator Kronecker

namespace UV

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def weightedFourShift (C : Matrix I J ℝ) (w : I → ℝ) (R : Fin 4 → I → ℝ) :
    EuclideanSpace ℝ (J × Fin 4) :=
  WithLp.toLp 2 (fun jc => weightedRoutingShift C w (R jc.2) jc.1)

def weightedFourPhase (C : Matrix I J ℝ) (w : I → ℝ) (R : Fin 4 → I → ℝ)
    (k : EuclideanSpace ℝ (J × Fin 4)) : ℝ :=
  ∑ c, ∑ i, w i * ((C *ᵥ WithLp.ofLp (euclideanBlockSlice k c)) i + R c i) ^ 2

def routingFourBasisSolution (C : Matrix I J ℝ) (R : Fin 4 → I → ℝ)
    (s : RoutingRowSet I J) : EuclideanSpace ℝ (J × Fin 4) :=
  WithLp.toLp 2 (fun jc => routingBasisSolution C (R jc.2) s jc.1)

theorem weightedFourShift_convex_mixture (C : Matrix I J ℝ)
    (w : I → ℝ) (R : Fin 4 → I → ℝ) (hw : ∀ i, 0 < w i)
    (hC : Function.Injective C.mulVec) :
    weightedFourShift C w R =
      ∑ s : RoutingRowSet I J, routingBasisProbability C w s • routingFourBasisSolution C R s := by
  ext jc
  have h := congrFun (weightedRoutingShift_convex_mixture C w (R jc.2) hw hC) jc.1
  change weightedRoutingShift C w (R jc.2) jc.1 =
    ((WithLp.linearEquiv 2 ℝ (J × Fin 4 → ℝ))
      (∑ s : RoutingRowSet I J, routingBasisProbability C w s • routingFourBasisSolution C R s)) jc
  rw [map_sum, Finset.sum_apply]
  simpa [routingFourBasisSolution] using h

theorem weightedFourShift_convex_norm_bound (C : Matrix I J ℝ)
    (w : I → ℝ) (R : Fin 4 → I → ℝ) (hw : ∀ i, 0 < w i)
    (hC : Function.Injective C.mulVec) {B : ℝ}
    (hB : ∀ s : RoutingRowSet I J, ‖routingFourBasisSolution C R s‖ ≤ B) :
    ‖weightedFourShift C w R‖ ≤ B := by
  rw [weightedFourShift_convex_mixture C w R hw hC]
  calc
    _ ≤ ∑ s : RoutingRowSet I J,
        ‖routingBasisProbability C w s • routingFourBasisSolution C R s‖ := norm_sum_le _ _
    _ ≤ ∑ s : RoutingRowSet I J, routingBasisProbability C w s * B := by
      apply Finset.sum_le_sum
      intro s _
      rw [norm_smul, Real.norm_of_nonneg (routingBasisProbability_nonneg C w hw hC s)]
      exact mul_le_mul_of_nonneg_left (hB s) (routingBasisProbability_nonneg C w hw hC s)
    _ = B := by rw [← Finset.sum_mul, routingBasisProbability_sum C w hw hC, one_mul]

theorem weightedFour_complete_square (C : Matrix I J ℝ)
    (w : I → ℝ) (R : Fin 4 → I → ℝ) (hw : ∀ i, 0 < w i)
    (hC : Function.Injective C.mulVec) (k : EuclideanSpace ℝ (J × Fin 4)) :
    weightedFourPhase C w R k =
      inner ℝ (k + weightedFourShift C w R)
        ((Matrix.toEuclideanCLM (n := J × Fin 4) (𝕜 := ℝ))
          (weightedRoutingGram C w ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ))
          (k + weightedFourShift C w R)) +
        ∑ c, weightedRoutingResidual C w (R c) := by
  rw [weightedFourPhase, euclidean_matrix_kronecker_one_inner]
  have h := weightedRouting_complete_square_components C w R hw hC
    (fun c => WithLp.ofLp (euclideanBlockSlice k c))
  convert h using 1
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
  simp only [star_trivial]
  rw [dotProduct_comm]
  rfl

omit [Fintype I] [DecidableEq I] in
def fourGaussianBoundConstant (J : Type*) [Fintype J] (B D : ℝ) : ℝ :=
  (1 + (2 : ℝ) ^ D * B ^ D) * gaussianMomentValue (Fintype.card (J × Fin 4)) 0 +
    (2 : ℝ) ^ D * gaussianMomentValue (Fintype.card (J × Fin 4)) D

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem fourGaussianBoundConstant_nonneg [Nonempty J] {B D : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D) : 0 ≤ fourGaussianBoundConstant J B D := by
  have hG0 := gaussianMomentValue_nonneg (J := J × Fin 4) (D := 0) (by norm_num)
  have hGD := gaussianMomentValue_nonneg (J := J × Fin 4) hD
  unfold fourGaussianBoundConstant
  positivity

/- The actual four-component affine polynomial Gaussian, with the exact
determinant power and original routing-matrix inverse norm. -/
omit [Fintype I] [DecidableEq I] in
theorem four_component_polynomial_gaussian_bound [Nonempty J]
    (A : Matrix J J ℝ) (hA : A.PosDef) (μ : EuclideanSpace ℝ (J × Fin 4))
    {B D : ℝ} (hB : 0 ≤ B) (hμ : ‖μ‖ ≤ B) (hD : 0 ≤ D) :
    (∫ k : EuclideanSpace ℝ (J × Fin 4), (1 + ‖k‖ ^ D) *
      exp (-inner ℝ (k + μ) ((Matrix.toEuclideanCLM (n := J × Fin 4) (𝕜 := ℝ))
        (A ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ)) (k + μ)))) ≤
      fourGaussianBoundConstant J B D * (1 + ‖A⁻¹‖ ^ (D / 2)) / A.det ^ 2 := by
  have h := positive_real_matrix_uniform_polynomial_gaussian_bound
    (A ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ)) (four_component_matrix_posDef A hA)
    μ hB hμ hD
  rw [four_component_matrix_sqrt_det] at h
  apply h.trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (fourGaussianBoundConstant_nonneg hB hD)
  apply add_le_add_left
  exact Real.rpow_le_rpow (norm_nonneg _)
    (euclidean_matrix_kronecker_one_inverse_norm_le (K := Fin 4) A) (by positivity)

/-- The literal source Gaussian estimate for the actual routed phase.
The only numerator hypothesis is its original polynomial growth bound;
joint Gaussian integrability is a conclusion. -/
theorem weightedFour_gaussian_bound [Nonempty J]
    (C : Matrix I J ℝ) (w : I → ℝ) (R : Fin 4 → I → ℝ)
    (hw : ∀ i, 0 < w i) (hC : Function.Injective C.mulVec)
    (N : EuclideanSpace ℝ (J × Fin 4) → ℝ) (hN : Measurable N)
    {CN B D : ℝ} (hCN : 0 ≤ CN) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hNB : ∀ k, |N k| ≤ CN * (1 + ‖k‖ ^ D))
    (hshift : ∀ s : RoutingRowSet I J, ‖routingFourBasisSolution C R s‖ ≤ B) :
    Integrable (fun k => |N k| * exp (-weightedFourPhase C w R k)) ∧
    (∫ k : EuclideanSpace ℝ (J × Fin 4), |N k| * exp (-weightedFourPhase C w R k)) ≤
      (CN * fourGaussianBoundConstant J B D) *
        (1 + ‖(weightedRoutingGram C w)⁻¹‖ ^ (D / 2)) / (weightedRoutingGram C w).det ^ 2 := by
  let A := weightedRoutingGram C w
  let M := A ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ)
  let μ := weightedFourShift C w R
  let F : EuclideanSpace ℝ (J × Fin 4) → ℝ := fun k =>
    (1 + ‖k‖ ^ D) * exp (-inner ℝ (k + μ)
      ((Matrix.toEuclideanCLM (n := J × Fin 4) (𝕜 := ℝ)) M (k + μ)))
  have hA : A.PosDef := weightedRoutingGram_posDef C w hw hC
  have hF : Integrable F :=
    (positive_real_matrix_polynomial_gaussian_bound M (four_component_matrix_posDef A hA) μ hD).1
  have hdom (k : EuclideanSpace ℝ (J × Fin 4)) :
      |N k| * exp (-weightedFourPhase C w R k) ≤ CN * F k := by
    have hres := weightedRouting_components_residual_nonneg C w R (fun i => (hw i).le)
    have he : exp (-weightedFourPhase C w R k) ≤
        exp (-inner ℝ (k + μ) ((Matrix.toEuclideanCLM (n := J × Fin 4) (𝕜 := ℝ)) M (k + μ))) := by
      apply exp_le_exp.mpr
      rw [weightedFour_complete_square C w R hw hC]
      change -(inner ℝ (k + μ) ((Matrix.toEuclideanCLM (n := J × Fin 4) (𝕜 := ℝ)) M (k + μ)) +
        ∑ c, weightedRoutingResidual C w (R c)) ≤ _
      linarith
    have hb := mul_le_mul (hNB k) he (exp_nonneg _) (by positivity)
    simpa only [F, mul_assoc] using hb
  have hphase : Continuous (weightedFourPhase C w R) := by
    unfold weightedFourPhase euclideanBlockSlice Matrix.mulVec dotProduct
    fun_prop
  have hf : Integrable (fun k => |N k| * exp (-weightedFourPhase C w R k)) := by
    apply (hF.const_mul CN).mono'
      (((continuous_abs.measurable.comp hN).mul
        (Real.continuous_exp.comp hphase.neg).measurable).aestronglyMeasurable)
    filter_upwards with k
    change ‖|N k| * exp (-weightedFourPhase C w R k)‖ ≤ CN * F k
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (exp_nonneg _))]
    exact hdom k
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∫ k, CN * F k := integral_mono_ae hf (hF.const_mul CN) (Filter.Eventually.of_forall hdom)
    _ = CN * ∫ k, F k := integral_const_mul _ _
    _ ≤ CN * (fourGaussianBoundConstant J B D * (1 + ‖A⁻¹‖ ^ (D / 2)) / A.det ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hCN
      exact four_component_polynomial_gaussian_bound A hA μ hB
        (weightedFourShift_convex_norm_bound C w R hw hC hshift) hD
    _ = _ := by ring

end UV
