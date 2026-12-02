import UV.ScalarRadialDerivatives
import UV.LaplaceDerivativeSquares

/-! The literal first and second invariant Taylor coefficients as radial
squares. The proof uses the actual positive proper-time representation and
absolutely integrable Fubini calculations, so no boundary term is assumed. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace UV

theorem oqed_scalar_width_pair_moment_integrable {a M m : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) (n : ℕ) :
    Integrable (scalarWidthPairMoment n)
      ((scalarLineWidthMeasure (oqedHeatMeasure a M) m).prod
        (scalarLineWidthMeasure (oqedHeatMeasure a M) m)) := by
  apply scalarWidthPairMoment_integrable _ hm n
  have hR : 0 < 4 * (min m M) ^ 2 := by have hmin := lt_min hm hM; positivity
  have hi := positive_real_moment_integrable hR (oqedScalarLaplaceMeasure_positive (M := M) ha m)
    (fun s hs hsR => oqedScalarLaplaceMeasure_exponential_integrable ha hM hm hs hsR)
    n (w := 0) (by linarith)
  simpa only [oqedScalarLaplaceMeasure, mul_zero, exp_zero, mul_one] using hi

theorem scalarRadialLine_first_derivative_moment {a M m u : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) (hu : 0 < u) :
    deriv (scalarRadialLine a M m) u =
      -positiveRealMoment (scalarLineWidthMeasure (oqedHeatMeasure a M) m) 1 u := by
  simpa only [iteratedDeriv_one, pow_one, neg_one_mul] using
    scalarRadialLine_iteratedDeriv ha hM hm hu 1

theorem scalarRadialLine_second_derivative_moment {a M m u : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) (hu : 0 < u) :
    deriv (deriv (scalarRadialLine a M m)) u =
      positiveRealMoment (scalarLineWidthMeasure (oqedHeatMeasure a M) m) 2 u := by
  have he := scalarRadialLine_iteratedDeriv ha hM hm hu 2
  norm_num only [iteratedDeriv_succ, iteratedDeriv_zero] at he
  simpa only [one_mul] using he

theorem scalarRadialLine_first_square_integrable {a M m : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) :
    IntegrableOn (fun u => u ^ 2 * deriv (scalarRadialLine a M m) u ^ 2) (Ioi 0) := by
  letI := scalarLineWidthMeasure_finite (oqedHeatMeasure a M) hm
  have hp := scalarLineWidthMeasure_positive (oqedHeatMeasure a M)
    (oqedHeatMeasure_no_negative ha M) (oqedHeatMeasure_no_atom_zero ha M) m
  apply (positive_laplace_first_square_integrable hp
    (oqed_scalar_width_pair_moment_integrable ha hM hm 1)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [scalarRadialLine_first_derivative_moment ha hM hm hu, neg_sq]

theorem scalarRadialLine_first_square_integral {a M m : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) :
    (∫ u in Ioi 0, u ^ 2 * deriv (scalarRadialLine a M m) u ^ 2) =
      2 * ∫ p, scalarWidthPairMoment 1 p
        ∂(scalarLineWidthMeasure (oqedHeatMeasure a M) m).prod
          (scalarLineWidthMeasure (oqedHeatMeasure a M) m) := by
  letI := scalarLineWidthMeasure_finite (oqedHeatMeasure a M) hm
  have hp := scalarLineWidthMeasure_positive (oqedHeatMeasure a M)
    (oqedHeatMeasure_no_negative ha M) (oqedHeatMeasure_no_atom_zero ha M) m
  rw [← positive_laplace_first_square_integral hp (oqed_scalar_width_pair_moment_integrable ha hM hm 1)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [scalarRadialLine_first_derivative_moment ha hM hm hu, neg_sq]

theorem scalarRadialLine_second_square_integrable {a M m : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) :
    IntegrableOn (fun u => u * (2 * deriv (scalarRadialLine a M m) u +
      u * deriv (deriv (scalarRadialLine a M m)) u) ^ 2) (Ioi 0) := by
  letI := scalarLineWidthMeasure_finite (oqedHeatMeasure a M) hm
  have hp := scalarLineWidthMeasure_positive (oqedHeatMeasure a M)
    (oqedHeatMeasure_no_negative ha M) (oqedHeatMeasure_no_atom_zero ha M) m
  apply (positive_laplace_laguerre_square_integrable hp
    (oqed_scalar_width_pair_moment_integrable ha hM hm 2)
    (fun u hu n => scalarLineWidth_moment_integrable ha hM hm hu.le n)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [scalarRadialLine_first_derivative_moment ha hM hm hu,
    scalarRadialLine_second_derivative_moment ha hM hm hu]
  ring

theorem scalarRadialLine_second_square_integral {a M m : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) :
    (∫ u in Ioi 0, u * (2 * deriv (scalarRadialLine a M m) u +
      u * deriv (deriv (scalarRadialLine a M m)) u) ^ 2) =
      6 * ∫ p, scalarWidthPairMoment 2 p
        ∂(scalarLineWidthMeasure (oqedHeatMeasure a M) m).prod
          (scalarLineWidthMeasure (oqedHeatMeasure a M) m) := by
  letI := scalarLineWidthMeasure_finite (oqedHeatMeasure a M) hm
  have hp := scalarLineWidthMeasure_positive (oqedHeatMeasure a M)
    (oqedHeatMeasure_no_negative ha M) (oqedHeatMeasure_no_atom_zero ha M) m
  rw [← positive_laplace_laguerre_square_integral hp (oqed_scalar_width_pair_moment_integrable ha hM hm 2)
    (fun u hu n => scalarLineWidth_moment_integrable ha hM hm hu.le n)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [scalarRadialLine_first_derivative_moment ha hM hm hu,
    scalarRadialLine_second_derivative_moment ha hM hm hu]
  ring

theorem scalarLaplace_first_coefficient_radial {a M m : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) :
    scalarLaplaceCoefficient a M m 1 =
      -(32 * Real.pi ^ 2)⁻¹ * ∫ u in Ioi 0, u ^ 2 * deriv (scalarRadialLine a M m) u ^ 2 := by
  rw [scalarRadialLine_first_square_integral ha hM hm]
  unfold scalarLaplaceCoefficient positiveLaplaceCoeff oqedScalarLaplaceMeasure
  rw [scalarLaplace_moment_as_width_pair _ hm]
  norm_num
  ring

theorem scalarLaplace_second_coefficient_radial {a M m : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) :
    scalarLaplaceCoefficient a M m 2 =
      (192 * Real.pi ^ 2)⁻¹ * ∫ u in Ioi 0,
        u * (2 * deriv (scalarRadialLine a M m) u + u * deriv (deriv (scalarRadialLine a M m)) u) ^ 2 := by
  rw [scalarRadialLine_second_square_integral ha hM hm]
  unfold scalarLaplaceCoefficient positiveLaplaceCoeff oqedScalarLaplaceMeasure
  rw [scalarLaplace_moment_as_width_pair _ hm]
  norm_num
  ring

theorem scalarInvariant_first_coefficient_radial {a M m : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) :
    scalarInvariantCoefficient a M m 1 =
      (-(32 * Real.pi ^ 2)⁻¹ * ∫ u in Ioi 0, u ^ 2 * deriv (scalarRadialLine a M m) u ^ 2 : ℝ) := by
  rw [scalarInvariantCoefficient_as_laplace ha hM hm, scalarLaplace_first_coefficient_radial ha hM hm]

theorem scalarInvariant_second_coefficient_radial {a M m : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) :
    scalarInvariantCoefficient a M m 2 =
      ((192 * Real.pi ^ 2)⁻¹ * ∫ u in Ioi 0,
        u * (2 * deriv (scalarRadialLine a M m) u + u * deriv (deriv (scalarRadialLine a M m)) u) ^ 2 : ℝ) := by
  rw [scalarInvariantCoefficient_as_laplace ha hM hm, scalarLaplace_second_coefficient_radial ha hM hm]

theorem scalar_first_coefficient_negative {a M m : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) :
    scalarLaplaceCoefficient a M m 1 < 0 := by
  have h := scalarLaplaceCoefficient_alternates ha hM hm 1
  norm_num only [pow_one, neg_one_mul] at h
  linarith

theorem scalar_second_coefficient_positive {a M m : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) :
    0 < scalarLaplaceCoefficient a M m 2 := by
  simpa only [neg_one_sq, one_mul] using scalarLaplaceCoefficient_alternates ha hM hm 2

end UV
