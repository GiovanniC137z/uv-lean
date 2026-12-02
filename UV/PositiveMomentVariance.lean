import UV.ScalarLaplace

/-! Cauchy--Schwarz for the first three actual moments, proved by integrating
the nonnegative two-point variance. -/
noncomputable section
open MeasureTheory Filter Set Real

namespace UV

theorem positive_measure_first_moment_square_le {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h1 : Integrable (fun x : ℝ => x) ν) (h2 : Integrable (fun x : ℝ => x ^ 2) ν) :
    (∫ x : ℝ, x ∂ν) ^ 2 ≤ (∫ _x : ℝ, (1 : ℝ) ∂ν) * ∫ x : ℝ, x ^ 2 ∂ν := by
  have ha := h2.comp_fst ν
  have hb := h1.mul_prod h1
  have hc := h2.comp_snd ν
  have he : (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂ν.prod ν) =
      2 * ((∫ _x : ℝ, (1 : ℝ) ∂ν) * (∫ x : ℝ, x ^ 2 ∂ν) - (∫ x : ℝ, x ∂ν) ^ 2) := by
    have hf : (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) =
        fun p => (p.1 ^ 2 - 2 * (p.1 * p.2)) + p.2 ^ 2 := by funext p; ring
    have hadd := integral_add (ha.sub (hb.const_mul 2)) hc
    simp only [Pi.sub_apply] at hadd
    rw [hf, hadd, integral_sub ha (hb.const_mul 2),
      integral_const_mul, integral_prod_mul (μ := ν) (ν := ν) (fun x : ℝ => x) (fun x : ℝ => x),
      integral_fun_fst (fun x : ℝ => x ^ 2), integral_fun_snd (fun x : ℝ => x ^ 2)]
    simp only [integral_const, smul_eq_mul, mul_one]
    ring
  have hn : 0 ≤ ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂ν.prod ν :=
    integral_nonneg fun p => sq_nonneg (p.1 - p.2)
  rw [he] at hn
  linarith

theorem scalarLaplace_coefficient_CauchySchwarz {a M m : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) :
    scalarLaplaceCoefficient a M m 1 ^ 2 ≤
      2 * scalarLaplaceCoefficient a M m 0 * scalarLaplaceCoefficient a M m 2 := by
  let ν := oqedScalarLaplaceMeasure a M m
  letI : IsFiniteMeasure ν := by
    dsimp only [ν, oqedScalarLaplaceMeasure]
    exact scalarLaplaceMeasure_finite (oqedHeatMeasure a M)
      (oqedHeatMeasure_no_negative ha M) (oqedHeatMeasure_no_atom_zero ha M)
      (oqedHeatMeasure_inverseMoment_finite ha M (by norm_num)) hm
  have hR : 0 < 4 * (min m M) ^ 2 := by have hmin := lt_min hm hM; positivity
  have hi (n : ℕ) : Integrable (fun x : ℝ => x ^ n) ν := by
    simpa only [ν, mul_zero, exp_zero, mul_one] using positive_real_moment_integrable hR
      (oqedScalarLaplaceMeasure_positive (M := M) ha m)
      (fun s hs hsR => oqedScalarLaplaceMeasure_exponential_integrable ha hM hm hs hsR)
      n (w := 0) (by linarith)
  have hv := positive_measure_first_moment_square_le (by simpa only [pow_one] using hi 1) (hi 2)
  have hC0 : scalarLaplaceCoefficient a M m 0 = ∫ _x : ℝ, (1 : ℝ) ∂ν := by
    simp [scalarLaplaceCoefficient, positiveLaplaceCoeff, positiveRealMoment, ν]
  have hC1 : scalarLaplaceCoefficient a M m 1 = -(∫ x : ℝ, x ∂ν) := by
    simp [scalarLaplaceCoefficient, positiveLaplaceCoeff, positiveRealMoment, ν]
  have hC2 : scalarLaplaceCoefficient a M m 2 = (∫ x : ℝ, x ^ 2 ∂ν) / 2 := by
    norm_num [scalarLaplaceCoefficient, positiveLaplaceCoeff, positiveRealMoment, ν]
  rw [hC0, hC1, hC2, neg_sq]
  nlinarith [hv]

end UV
