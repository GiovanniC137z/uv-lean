import UV.PolynomialStieltjesBounds

/-! A rational polynomial residual certificate for the quadratic Stieltjes
integrals in the four Ward benchmarks. -/
noncomputable section
open MeasureTheory Set Filter Real

namespace UV

def wardQuadraticStieltjes (t : ℝ) : ℝ :=
  ∫ x : ℝ in Ioi 0, exp (-x) / (x ^ 2 + t * x + 4)

def wardQuadraticPolynomial (t : ℤ) : List ℤ := [4, t, 1]

def wardCertificateResidual (t D : ℤ) (cs : List ℤ) : List ℤ :=
  integerPolynomialAdd [D] ((integerPolynomialMul (wardQuadraticPolynomial t) cs).map (fun z => (-1) * z))

def wardCertificateLower (t D : ℤ) (cs : List ℤ) : List ℤ :=
  integerPolynomialAdd (cs.map (fun z => (2 * D) * z))
    ((integerPolynomialMul (wardQuadraticPolynomial t) (integerPolynomialMul cs cs)).map (fun z => (-1) * z))

theorem wardQuadraticPolynomial_eval (t : ℤ) (x : ℝ) :
    integerPolynomialEval (wardQuadraticPolynomial t) x = x ^ 2 + (t : ℝ) * x + 4 := by
  simp only [wardQuadraticPolynomial, integerPolynomialEval, Int.cast_ofNat, Int.cast_one]
  ring

theorem wardCertificateResidual_eval (t D : ℤ) (cs : List ℤ) (x : ℝ) :
    integerPolynomialEval (wardCertificateResidual t D cs) x =
      (D : ℝ) - (x ^ 2 + (t : ℝ) * x + 4) * integerPolynomialEval cs x := by
  simp only [wardCertificateResidual, integerPolynomialEval_add, integerPolynomialEval_map,
    integerPolynomialEval_mul, wardQuadraticPolynomial_eval, integerPolynomialEval,
    Int.cast_neg, Int.cast_one]
  ring

theorem wardCertificateLower_eval (t D : ℤ) (cs : List ℤ) (x : ℝ) :
    integerPolynomialEval (wardCertificateLower t D cs) x =
      2 * (D : ℝ) * integerPolynomialEval cs x -
        (x ^ 2 + (t : ℝ) * x + 4) * integerPolynomialEval cs x ^ 2 := by
  simp only [wardCertificateLower, integerPolynomialEval_add, integerPolynomialEval_map,
    integerPolynomialEval_mul, wardQuadraticPolynomial_eval, Int.cast_mul, Int.cast_ofNat,
    Int.cast_neg, Int.cast_one]
  ring

theorem wardQuadraticStieltjes_integrable {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun x : ℝ => exp (-x) / (x ^ 2 + t * x + 4)) (Ioi 0) := by
  have hi := (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).div_const 4
  apply hi.mono'
  · apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    rw [Real.norm_of_nonneg (by positivity)]
    simpa only [neg_one_mul] using
      div_le_div_of_nonneg_left (exp_nonneg (-x)) (by norm_num : (0 : ℝ) < 4)
        (show 4 ≤ x ^ 2 + t * x + 4 by nlinarith [sq_nonneg x, mul_nonneg ht hx0.le])

theorem wardQuadratic_polynomial_bounds (t D : ℤ) (ht : 0 ≤ t) (hD : 0 < D)
    (cs : List ℤ) :
    (integerPolynomialMoment 0 (wardCertificateLower t D cs) : ℝ) / (D : ℝ) ^ 2 ≤
      wardQuadraticStieltjes t ∧
    wardQuadraticStieltjes t ≤
      ((integerPolynomialMoment 0 (wardCertificateLower t D cs) : ℝ) +
        (integerPolynomialMoment 0 (integerPolynomialMul
          (wardCertificateResidual t D cs) (wardCertificateResidual t D cs)) : ℝ) / 4) / (D : ℝ) ^ 2 := by
  let rs := wardCertificateResidual t D cs
  let ss := integerPolynomialMul rs rs
  let ls := wardCertificateLower t D cs
  let f := fun x : ℝ => integerPolynomialEval ss x * exp (-x) / (x ^ 2 + (t : ℝ) * x + 4)
  have ht' : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hD' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hs (x : ℝ) : integerPolynomialEval ss x = integerPolynomialEval rs x ^ 2 := by
    dsimp [ss]
    rw [integerPolynomialEval_mul]
    ring
  have hi : IntegrableOn (fun x : ℝ => integerPolynomialEval ss x * exp (-x)) (Ioi 0) := by
    simpa only [pow_zero, one_mul] using integerPolynomial_exponential_integrable ss 0
  have hl : IntegrableOn (fun x : ℝ => integerPolynomialEval ls x * exp (-x)) (Ioi 0) := by
    simpa only [pow_zero, one_mul] using integerPolynomial_exponential_integrable ls 0
  have hf : IntegrableOn f (Ioi 0) := by
    apply (hi.div_const 4).mono'
    · apply Measurable.aestronglyMeasurable
      exact (((integerPolynomialEval_continuous ss).measurable.mul (by fun_prop)).div (by fun_prop))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      dsimp only [f]
      rw [hs, Real.norm_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (show 4 ≤ x ^ 2 + (t : ℝ) * x + 4 by nlinarith [sq_nonneg x, mul_nonneg ht' hx0.le])
  have hlo : 0 ≤ ∫ x in Ioi 0, f x := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    dsimp only [f]
    rw [hs]
    positivity
  have hhi : (∫ x in Ioi 0, f x) ≤ (integerPolynomialMoment 0 ss : ℝ) / 4 := by
    have h := integral_mono_ae hf (hi.div_const 4) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      dsimp only [f]
      rw [hs]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (show 4 ≤ x ^ 2 + (t : ℝ) * x + 4 by nlinarith [sq_nonneg x, mul_nonneg ht' hx0.le]))
    rw [integral_div] at h
    have hm := integerPolynomial_exponential_moment ss 0
    simp only [pow_zero, one_mul] at hm
    rwa [hm] at h
  have he : (D : ℝ) ^ 2 * wardQuadraticStieltjes t =
      (integerPolynomialMoment 0 ls : ℝ) + ∫ x in Ioi 0, f x := by
    unfold wardQuadraticStieltjes
    rw [← integral_const_mul]
    have heq : ∀ x ∈ Ioi (0 : ℝ),
        (D : ℝ) ^ 2 * (exp (-x) / (x ^ 2 + (t : ℝ) * x + 4)) =
          integerPolynomialEval ls x * exp (-x) + f x := by
      intro x hx
      have hx0 : 0 < x := hx
      have hden : x ^ 2 + (t : ℝ) * x + 4 ≠ 0 := by positivity
      dsimp only [f, ls]
      rw [hs, show integerPolynomialEval rs x = (D : ℝ) -
        (x ^ 2 + (t : ℝ) * x + 4) * integerPolynomialEval cs x from wardCertificateResidual_eval t D cs x,
        wardCertificateLower_eval]
      field_simp [hden]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_add hl hf]
    have hm := integerPolynomial_exponential_moment ls 0
    simpa only [pow_zero, one_mul] using congrArg (fun z => z + ∫ x in Ioi 0, f x) hm
  constructor
  · apply (div_le_iff₀ (sq_pos_of_pos hD')).mpr
    nlinarith
  · apply (le_div_iff₀ (sq_pos_of_pos hD')).mpr
    nlinarith

end UV
