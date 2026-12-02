import UV.PositiveMatrixGaussian
import UV.AdditiveSelectedMajorant

/-! Polynomial Gaussian bounds retaining both the constant numerator term
and the affine shift, with exact determinant and inverse operator norm. -/
noncomputable section
open MeasureTheory Set Real Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace UV

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

def gaussianMomentValue (n : ℕ) (D : ℝ) : ℝ :=
  π ^ ((n : ℝ) / 2) * Gamma (((n : ℝ) + D) / 2) / Gamma ((n : ℝ) / 2)

omit [DecidableEq J] in
theorem euclidean_gaussian_moment_value {D : ℝ} (hD : 0 ≤ D) :
    (∫ x : EuclideanSpace ℝ J, ‖x‖ ^ D * exp (-‖x‖ ^ 2)) =
      gaussianMomentValue (Fintype.card J) D := by
  simpa [gaussianMomentValue] using
    finite_dimensional_radial_gaussian_integral (E := EuclideanSpace ℝ J) hD
      (show (0 : ℝ) < 1 by norm_num)

omit [DecidableEq J] in
theorem gaussianMomentValue_nonneg {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ gaussianMomentValue (Fintype.card J) D := by
  rw [← euclidean_gaussian_moment_value (J := J) hD]
  exact integral_nonneg fun _ => by positivity

omit [DecidableEq J] in
theorem euclidean_gaussian_integrable :
    Integrable (fun x : EuclideanSpace ℝ J => exp (-‖x‖ ^ 2)) := by
  simpa using finite_dimensional_radial_gaussian_integrable (E := EuclideanSpace ℝ J)
    (d := 0) (b := 1) (by norm_num) (by norm_num)

omit [Nonempty J] in
theorem real_matrix_factor_inverse_rpow (A B : Matrix J J ℝ)
    (hfactor : A = B.transpose * B) (D : ℝ) :
    ‖B⁻¹‖ ^ D = ‖A⁻¹‖ ^ (D / 2) := by
  rw [← real_matrix_factor_inverse_norm_sq A B hfactor,
    ← Real.rpow_natCast ‖B⁻¹‖ 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

/-- The actual affine polynomial Gaussian integral, with a constant term
that remains present when the inverse matrix norm tends to zero. -/
theorem positive_real_matrix_polynomial_gaussian_bound
    (A : Matrix J J ℝ) (hA : A.PosDef) (μ : EuclideanSpace ℝ J)
    {D : ℝ} (hD : 0 ≤ D) :
    Integrable (fun x : EuclideanSpace ℝ J => (1 + ‖x‖ ^ D) *
      exp (-inner ℝ (x + μ) ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A (x + μ)))) ∧
    (∫ x : EuclideanSpace ℝ J, (1 + ‖x‖ ^ D) *
      exp (-inner ℝ (x + μ) ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A (x + μ)))) ≤
      ((1 + (2 : ℝ) ^ D * ‖μ‖ ^ D) * gaussianMomentValue (Fintype.card J) 0 +
        (2 : ℝ) ^ D * ‖A⁻¹‖ ^ (D / 2) * gaussianMomentValue (Fintype.card J) D) /
        sqrt A.det := by
  obtain ⟨B, hB, hfactor⟩ := positive_real_matrix_factor A hA
  let e := realMatrixEuclideanEquiv B hB
  let c0 := 1 + (2 : ℝ) ^ D * ‖μ‖ ^ D
  let cD := (2 : ℝ) ^ D * ‖A⁻¹‖ ^ (D / 2)
  let G : EuclideanSpace ℝ J → ℝ := fun y =>
    c0 * exp (-‖y‖ ^ 2) + cD * (‖y‖ ^ D * exp (-‖y‖ ^ 2))
  have h0 := euclidean_gaussian_integrable (J := J)
  have hdeg : Integrable (fun y : EuclideanSpace ℝ J => ‖y‖ ^ D * exp (-‖y‖ ^ 2)) := by
    simpa using finite_dimensional_radial_gaussian_integrable (E := EuclideanSpace ℝ J) hD
      (show (0 : ℝ) < 1 by norm_num)
  have hG : Integrable G := (h0.const_mul c0).add (hdeg.const_mul cD)
  have hroute := routing_integrable volume e (e μ) hG
  have hbound (x : EuclideanSpace ℝ J) :
      (1 + ‖x‖ ^ D) * exp (-inner ℝ (x + μ)
        ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A (x + μ))) ≤ G (e x + e μ) := by
    let y := e x + e μ
    have hinv : e.symm y = x + μ := by dsimp only [y]; rw [← map_add]; simp
    have hop := e.symm.toContinuousLinearMap.le_opNorm y
    change ‖e.symm y‖ ≤ ‖(Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) B⁻¹‖ * ‖y‖ at hop
    rw [hinv, ← Matrix.cstar_norm_def] at hop
    have hn : ‖x‖ ≤ ‖B⁻¹‖ * ‖y‖ + ‖μ‖ := by
      have hsub := norm_sub_le (x + μ) μ
      rw [add_sub_cancel_right] at hsub
      linarith
    have hp := Real.rpow_le_rpow (norm_nonneg x) hn hD
    have hadd := real_add_rpow_coarse
      (mul_nonneg (norm_nonneg B⁻¹) (norm_nonneg y)) (norm_nonneg μ) hD
    rw [Real.mul_rpow (norm_nonneg B⁻¹) (norm_nonneg y),
      real_matrix_factor_inverse_rpow A B hfactor D] at hadd
    have he : inner ℝ (x + μ) ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A (x + μ)) = ‖y‖ ^ 2 := by
      dsimp only [y]
      rw [← map_add]
      exact hfactor ▸ (real_matrix_factor_norm_sq B (x + μ)).symm
    rw [he]
    have hmul := mul_le_mul_of_nonneg_right (hp.trans hadd) (exp_nonneg (-‖y‖ ^ 2))
    change (1 + ‖x‖ ^ D) * exp (-‖y‖ ^ 2) ≤ G y
    dsimp only [G, c0, cD]
    nlinarith
  have hf : Integrable (fun x : EuclideanSpace ℝ J => (1 + ‖x‖ ^ D) *
      exp (-inner ℝ (x + μ) ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A (x + μ)))) := by
    have hc : Continuous (fun x : EuclideanSpace ℝ J => (1 + ‖x‖ ^ D) *
        exp (-inner ℝ (x + μ) ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A (x + μ)))) :=
      (continuous_const.add (continuous_norm.rpow_const fun _ => Or.inr hD)).mul (by fun_prop)
    apply hroute.mono' hc.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity)]
    exact hbound x
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∫ x : EuclideanSpace ℝ J, G (e x + e μ) :=
      integral_mono_ae hf hroute (Filter.Eventually.of_forall hbound)
    _ = |B.det⁻¹| * ∫ y : EuclideanSpace ℝ J, G y := by
      rw [routing_integral volume e (e μ) G, realMatrixEuclideanEquiv_det]
    _ = |B.det⁻¹| *
        (c0 * gaussianMomentValue (Fintype.card J) 0 + cD * gaussianMomentValue (Fintype.card J) D) := by
      dsimp only [G]
      rw [integral_add (h0.const_mul c0) (hdeg.const_mul cD), integral_const_mul,
        integral_const_mul, euclidean_gaussian_moment_value hD]
      congr 2
      have h := euclidean_gaussian_moment_value (J := J) (D := 0) (by norm_num)
      exact congrArg (fun z => c0 * z) (by simpa only [Real.rpow_zero, one_mul] using h)
    _ = _ := by
      have hd : A.det = B.det ^ 2 := by rw [hfactor, Matrix.det_mul, Matrix.det_transpose]; ring
      rw [hd, sqrt_sq_eq_abs, abs_inv]
      dsimp only [c0, cD]
      ring

/-- A width-independent bound on the shift gives the literal source form
C*(1+norm(A^-1)^(D/2))/sqrt(det A). -/
theorem positive_real_matrix_uniform_polynomial_gaussian_bound
    (A : Matrix J J ℝ) (hA : A.PosDef) (μ : EuclideanSpace ℝ J)
    {B D : ℝ} (hB : 0 ≤ B) (hμ : ‖μ‖ ≤ B) (hD : 0 ≤ D) :
    (∫ x : EuclideanSpace ℝ J, (1 + ‖x‖ ^ D) *
      exp (-inner ℝ (x + μ) ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ)) A (x + μ)))) ≤
      ((1 + (2 : ℝ) ^ D * B ^ D) * gaussianMomentValue (Fintype.card J) 0 +
        (2 : ℝ) ^ D * gaussianMomentValue (Fintype.card J) D) *
      (1 + ‖A⁻¹‖ ^ (D / 2)) / sqrt A.det := by
  have h := (positive_real_matrix_polynomial_gaussian_bound A hA μ hD).2
  have hμp := Real.rpow_le_rpow (norm_nonneg μ) hμ hD
  have hG0 := gaussianMomentValue_nonneg (J := J) (D := 0) (by norm_num)
  have hGD := gaussianMomentValue_nonneg (J := J) hD
  have hBpow : 0 ≤ B ^ D := Real.rpow_nonneg hB D
  have hp : 0 ≤ (2 : ℝ) ^ D := by positivity
  have hA0 : 0 ≤ ‖A⁻¹‖ ^ (D / 2) := by positivity
  apply h.trans
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hμp (mul_nonneg hp hG0),
    mul_nonneg ((mul_nonneg (show 0 ≤ 1 + 2 ^ D * B ^ D by positivity) hG0)) hA0,
    mul_nonneg hp hGD]

end UV
