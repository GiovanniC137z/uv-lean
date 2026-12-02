import UV.GlobalConvergence

/-! The exact real-degree Gaussian moment in every positive dimension. The
zero-dimensional case is separately stated: the Gamma quotient printed in the
source requires positive dimension. -/
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal BigOperators

namespace UV

theorem general_radial_gaussian_integrable {n : ℕ} (hn : 0 < n) {d b : ℝ}
    (hd : 0 ≤ d) (hb : 0 < b) :
    Integrable (fun q : EuclideanSpace ℝ (Fin n) =>
      ‖q‖ ^ d * exp (-b * ‖q‖ ^ 2)) := by
  letI : NeZero n := ⟨hn.ne'⟩
  apply (integrable_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin n)) volume
    (f := fun r : ℝ => r ^ d * exp (-b * r ^ 2))).mpr
  have h := integrableOn_rpow_mul_exp_neg_mul_sq hb
    (show -1 < (n : ℝ) - 1 + d by have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn; linarith)
  apply h.congr_fun _ measurableSet_Ioi
  intro r hr
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  rw [← mul_assoc, ← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr]
  rw [Nat.cast_sub hn, Nat.cast_one]

/-- Arbitrary positive dimension and arbitrary nonnegative real numerator
order, with the exact Gamma normalization. -/
theorem general_radial_gaussian_integral {n : ℕ} (hn : 0 < n) {d b : ℝ}
    (hd : 0 ≤ d) (hb : 0 < b) :
    (∫ q : EuclideanSpace ℝ (Fin n), ‖q‖ ^ d * exp (-b * ‖q‖ ^ 2)) =
      π ^ ((n : ℝ) / 2) * b ^ (-((n : ℝ) + d) / 2) *
        Gamma (((n : ℝ) + d) / 2) / Gamma ((n : ℝ) / 2) := by
  letI : NeZero n := ⟨hn.ne'⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [integral_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin n)) volume
    (fun r : ℝ => r ^ d * exp (-b * r ^ 2))]
  have hrad : (∫ r : ℝ in Ioi 0,
      r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) •
        (r ^ d * exp (-b * r ^ 2))) =
      ∫ r : ℝ in Ioi 0, r ^ ((n : ℝ) - 1 + d) * exp (-b * r ^ 2) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
    rw [← mul_assoc, ← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr,
      Nat.cast_sub hn, Nat.cast_one]
  rw [hrad]
  have hradval := integral_rpow_mul_exp_neg_mul_rpow (p := 2)
    (q := (n : ℝ) - 1 + d) (by norm_num) (by linarith) hb
  simp only [Real.rpow_two] at hradval
  rw [hradval]
  have hsqrt : (√π) ^ n = π ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring
  have hball : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      π ^ ((n : ℝ) / 2) / Gamma ((n : ℝ) / 2 + 1) := by
    rw [measureReal_def, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity), hsqrt]
  simp only [finrank_euclideanSpace, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  rw [hball, Real.Gamma_add_one (by positivity)]
  have he : (n : ℝ) - 1 + d + 1 = n + d := by ring
  rw [he]
  field_simp

/-- The exact display `eq:Gaussian-moment-exact` for a positive loop count. -/
theorem loop_radial_gaussian_integral {L : ℕ} (hL : 0 < L) {d : ℝ} (hd : 0 ≤ d) :
    (∫ q : EuclideanSpace ℝ (Fin (4 * L)), ‖q‖ ^ d * exp (-‖q‖ ^ 2)) =
      π ^ ((4 * L : ℕ) / 2 : ℝ) * Gamma (((4 * L : ℕ) + d) / 2) /
        Gamma ((4 * L : ℕ) / 2 : ℝ) := by
  simpa using general_radial_gaussian_integral (Nat.mul_pos (by norm_num) hL) hd
    (show (0 : ℝ) < 1 by norm_num)

/-- The same exact radial integral in an arbitrary nontrivial finite
real inner-product space, transported by its actual volume-preserving
orthonormal coordinate map. -/
theorem finite_dimensional_radial_gaussian_integral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {d b : ℝ} (hd : 0 ≤ d) (hb : 0 < b) :
    (∫ q : E, ‖q‖ ^ d * exp (-b * ‖q‖ ^ 2)) =
      π ^ ((Module.finrank ℝ E : ℝ) / 2) * b ^ (-((Module.finrank ℝ E : ℝ) + d) / 2) *
        Gamma (((Module.finrank ℝ E : ℝ) + d) / 2) / Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
  let B := stdOrthonormalBasis ℝ E
  have h := B.measurePreserving_repr_symm.integral_comp
    B.repr.symm.toHomeomorph.measurableEmbedding
    (fun q : E => ‖q‖ ^ d * exp (-b * ‖q‖ ^ 2))
  simp only [LinearIsometryEquiv.norm_map] at h
  exact h.symm.trans (general_radial_gaussian_integral
    (n := Module.finrank ℝ E) Module.finrank_pos hd hb)

theorem finite_dimensional_radial_gaussian_integrable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {d b : ℝ} (hd : 0 ≤ d) (hb : 0 < b) :
    Integrable (fun q : E => ‖q‖ ^ d * exp (-b * ‖q‖ ^ 2)) := by
  let B := stdOrthonormalBasis ℝ E
  have h := B.measurePreserving_repr.integrable_comp_emb
    B.repr.toHomeomorph.measurableEmbedding
    (g := fun q : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
      ‖q‖ ^ d * exp (-b * ‖q‖ ^ 2))
  simpa only [Function.comp_def, LinearIsometryEquiv.norm_map] using
    h.mpr (general_radial_gaussian_integrable (n := Module.finrank ℝ E) Module.finrank_pos hd hb)

/-- Zero-dimensional Lebesgue measure is the unit mass at the origin. -/
theorem zero_dimensional_gaussian_integral :
    (∫ q : EuclideanSpace ℝ (Fin 0), ‖q‖ ^ (0 : ℝ) * exp (-‖q‖ ^ 2)) = 1 := by
  rw [volume_euclideanSpace_eq_dirac]
  simp

/-- The source Gamma quotient requires n>0: its literal n=D=0
specialization is zero, whereas the actual Gaussian integral is one. -/
theorem zero_dimensional_gaussian_gamma_formula_fails :
    (∫ q : EuclideanSpace ℝ (Fin 0), ‖q‖ ^ (0 : ℝ) * exp (-‖q‖ ^ 2)) ≠
      π ^ ((0 : ℝ) / 2) * Gamma (((0 : ℝ) + 0) / 2) / Gamma ((0 : ℝ) / 2) := by
  rw [zero_dimensional_gaussian_integral]
  norm_num [Real.Gamma_zero]

end UV
