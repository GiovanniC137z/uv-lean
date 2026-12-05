import UV.SewnGaussianConditioning
import UV.ExpandedNormalWordIntegralRadialMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The determinant-normalized Lebesgue density retained by an unnormalized
delta seam. The conditional expectation and the seam marginal are distinct
factors in the disintegration of the original Gaussian law. -/

noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix MatrixOrder ENNReal

namespace UV.SewnGaussianScores

variable {n r : ℕ}

private def standardFactor (n : ℕ) : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2)

private theorem standard_density (n : ℕ) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1) =
      volume.withDensity (fun x : Fin n → ℝ =>
        ENNReal.ofReal (standardFactor n * Real.exp (-(x ⬝ᵥ x) / 2))) := by
  have hg : gaussianReal 0 1 = volume.withDensity (fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x)) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  rw [hg]
  rw [UV.ExpandedNormalWord.pi_withDensity_real _ (fun _ => gaussianPDFReal 0 1)
    (fun _ => measurable_gaussianPDFReal _ _), ← volume_pi]
  congr 1
  funext x
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (x i)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  congr 1
  · rw [standardFactor, Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_mul_natCast (by positivity),
      ← Real.rpow_neg (by positivity)]
    congr 1
    ring
  · unfold dotProduct
    simp [sq, ← Finset.sum_div, Finset.sum_neg_distrib]

private theorem map_density_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {w : β → ℝ≥0∞} (hw : Measurable w) :
    (μ.withDensity (w ∘ f)).map f = (μ.map f).withDensity w := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF hf, lintegral_withDensity_eq_lintegral_mul _ (g := fun x => F (f x)) (hw.comp hf) (hF.comp hf),
    lintegral_withDensity_eq_lintegral_mul _ hw hF, lintegral_map (f := w * F) (hw.mul hF) hf]
  rfl

/-- The full finite-dimensional Gaussian density for strictly positive
covariance, including the reference determinant and dimension factors. -/
theorem law_withDensity (m : Fin n → ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) :
    law m G = volume.withDensity (fun y =>
      ENNReal.ofReal (((2 * Real.pi) ^ (-(n : ℝ) / 2)) / Real.sqrt G.det *
        Real.exp (-((y-m) ⬝ᵥ G⁻¹ *ᵥ (y-m)) / 2))) := by
  let R := CFC.sqrt G
  let f := fun x => m + R *ᵥ x
  have hr : R.PosDef := hG.posDef_sqrt
  have hsq : R * R = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  have hsym : Rᵀ = R := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hr.isHermitian.eq
  have hdet : Real.sqrt G.det = R.det := by
    rw [← hsq, det_mul, Real.sqrt_mul_self hr.det_pos.le]
  have hR : IsUnit R.det := isUnit_iff_ne_zero.mpr hr.det_pos.ne'
  have hi : Rᵀ * G⁻¹ * R = 1 := by
    rw [hsym, ← hsq, Matrix.mul_inv_rev, ← Matrix.mul_assoc R, R.mul_nonsing_inv hR,
      Matrix.one_mul, R.nonsing_inv_mul hR]
  have hquad (x : Fin n → ℝ) : (R *ᵥ x) ⬝ᵥ G⁻¹ *ᵥ (R *ᵥ x) = x ⬝ᵥ x := by
    calc
      _ = x ⬝ᵥ Rᵀ *ᵥ (G⁻¹ *ᵥ (R *ᵥ x)) := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
      _ = _ := by rw [mulVec_mulVec, mulVec_mulVec, hi, one_mulVec]
  have hm : Measurable (R *ᵥ ·) := by
    apply measurable_pi_lambda; intro i
    change Measurable (fun x : Fin n → ℝ => ∑ j, R i j*x j)
    fun_prop
  have hf : Measurable f := measurable_const.add hm
  let w := fun y : Fin n → ℝ => ENNReal.ofReal (standardFactor n *
    Real.exp (-((y-m) ⬝ᵥ G⁻¹ *ᵥ (y-m)) / 2))
  have hw : Measurable w := by
    unfold w dotProduct mulVec
    fun_prop
  have hj : (volume : Measure (Fin n → ℝ)).map f =
      ENNReal.ofReal R.det⁻¹ • volume := by
    change Measure.map ((m + ·) ∘ (R *ᵥ ·)) volume = _
    rw [← Measure.map_map (measurable_const_add _) hm]
    change ((Measure.map (Matrix.toLin' R) volume).map (m+·)) = _
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hr.det_pos.ne', Measure.map_smul,
      Measure.IsAddLeftInvariant.map_add_left_eq_self, abs_of_pos (inv_pos.mpr hr.det_pos)]
  have hweight : (fun x : Fin n → ℝ => ENNReal.ofReal (standardFactor n *
      Real.exp (-(x ⬝ᵥ x) / 2))) = w ∘ f := by
    funext x
    simp only [w, f, Function.comp_apply, add_sub_cancel_left, hquad]
  unfold law
  rw [standard_density, hweight, map_density_comp _ hf hw, hj, withDensity_smul_measure,
    ← withDensity_smul _ hw]
  congr 1
  funext y
  simp only [Pi.smul_apply, smul_eq_mul, w, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.det_pos.le),
    standardFactor, hdet, div_eq_mul_inv]
  congr 1
  ring

/-- The unnormalized seam inserts its marginal Lebesgue density at the
boundary value, whereas the inner expectation uses the normalized law. -/
theorem seam_disintegration_lebesgue (m : Fin n → ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.PosDef) (D : Matrix (Fin r) (Fin n) ℝ) (hD : Function.Injective D.vecMul)
    (F : (Fin r → ℝ) × (Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    let M := D * G * Dᵀ
    (∫⁻ y, F (D *ᵥ y, y) ∂law m G) =
      ∫⁻ a, ∫⁻ y, F (a,y) ∂law (seamMean m G D a) (seamCov G D)
        ∂volume.withDensity (fun a => ENNReal.ofReal (
          ((2 * Real.pi) ^ (-(r : ℝ) / 2)) / Real.sqrt M.det *
            Real.exp (-((a-D *ᵥ m) ⬝ᵥ M⁻¹ *ᵥ (a-D *ᵥ m)) / 2))) := by
  dsimp only
  have hM : (D * G * Dᵀ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hG.mul_mul_conjTranspose_same hD
  rw [seam_disintegration m G hG D hD F hF, law_withDensity _ _ hM]

end UV.SewnGaussianScores
