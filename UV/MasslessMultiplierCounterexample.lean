import UV.CoordinateHeatCovariance

/-! The preliminary coordinate-space paragraph calls the multiplier bounded
for all m ≥ 0. The finite positive law δ₀ and m = 0 are an explicit
counterexample. Local integrability, rather than boundedness, is the property
needed for the tempered-distribution construction. -/

noncomputable section
open MeasureTheory Set Real
namespace UV

theorem massless_dirac_covariance_multiplier (a : ℝ) (q : ScalarMomentum) :
    measureCovarianceMultiplier (Measure.dirac 0) a 0 q = (‖q‖ ^ 2)⁻¹ := by
  simp [measureCovarianceMultiplier, laplace]

theorem massless_dirac_covariance_multiplier_unbounded (a C : ℝ) :
    ∃ q : ScalarMomentum, q ≠ 0 ∧
      C < measureCovarianceMultiplier (Measure.dirac 0) a 0 q := by
  let t : ℝ := |C| + 1
  have ht : 0 < t := by dsimp [t]; positivity
  let q : ScalarMomentum := EuclideanSpace.single 0 t⁻¹
  have hn : ‖q‖ = t⁻¹ := by
    simp only [q, EuclideanSpace.norm_single, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht)]
  refine ⟨q, norm_pos_iff.mp (by rw [hn]; exact inv_pos.mpr ht), ?_⟩
  rw [massless_dirac_covariance_multiplier, hn, inv_pow, inv_inv]
  dsimp [t]
  nlinarith [le_abs_self C, abs_nonneg C, sq_nonneg (|C|)]

theorem massless_dirac_covariance_multiplier_not_bounded (a : ℝ) :
    ¬ ∃ C : ℝ, ∀ q : ScalarMomentum,
      measureCovarianceMultiplier (Measure.dirac 0) a 0 q ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨q, _, hq⟩ := massless_dirac_covariance_multiplier_unbounded a C
  exact (not_lt_of_ge (hC q)) hq

end UV
