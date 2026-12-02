import UV.ScalarDerivativeCoefficients

/-! The zeroth radial coefficient with the exact u=k² normalization. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace UV

theorem positive_laplace_zero_square_density {σ : Measure ℝ} [SFinite σ] (u : ℝ) :
    u * positiveRealLaplace σ u ^ 2 =
      ∫ p, widthExponentialMonomial 1 (fun _ => 1) p u ∂σ.prod σ := by
  have he := positive_laplace_moment_square_pair (σ := σ) 0 u
  simp only [positiveRealMoment, pow_zero, one_mul] at he
  unfold positiveRealLaplace
  rw [he, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [widthExponentialMonomial, one_mul, pow_one]

theorem scalarRadialLine_zero_square_integrable {a M m : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) :
    IntegrableOn (fun u => u * scalarRadialLine a M m u ^ 2) (Ioi 0) := by
  let σ := scalarLineWidthMeasure (oqedHeatMeasure a M) m
  letI := scalarLineWidthMeasure_finite (oqedHeatMeasure a M) hm
  have hp := scalarLineWidthMeasure_positive (oqedHeatMeasure a M)
    (oqedHeatMeasure_no_negative ha M) (oqedHeatMeasure_no_atom_zero ha M) m
  have hi : Integrable (fun p : ℝ × ℝ => 1 / (p.1 + p.2) ^ (1 + 1)) (σ.prod σ) := by
    have hx := oqed_scalar_width_pair_moment_integrable ha hM hm 0
    unfold scalarWidthPairMoment at hx
    simpa only [pow_zero] using hx
  have hj := widthExponentialMonomial_joint_integrable hp 1 (by fun_prop)
    (Eventually.of_forall fun _ => zero_le_one) hi
  apply hj.integral_prod_right.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [scalarRadialLine_eq_laplace ha.le hm hu.le M, positive_laplace_zero_square_density]

theorem scalarLaplace_zero_coefficient_radial {a M m : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) :
    scalarLaplaceCoefficient a M m 0 =
      (16 * Real.pi ^ 2)⁻¹ * ∫ u in Ioi 0, u * scalarRadialLine a M m u ^ 2 := by
  let σ := scalarLineWidthMeasure (oqedHeatMeasure a M) m
  letI := scalarLineWidthMeasure_finite (oqedHeatMeasure a M) hm
  have hp := scalarLineWidthMeasure_positive (oqedHeatMeasure a M)
    (oqedHeatMeasure_no_negative ha M) (oqedHeatMeasure_no_atom_zero ha M) m
  have hi : Integrable (fun p : ℝ × ℝ => 1 / (p.1 + p.2) ^ (1 + 1)) (σ.prod σ) := by
    have hx := oqed_scalar_width_pair_moment_integrable ha hM hm 0
    unfold scalarWidthPairMoment at hx
    simpa only [pow_zero] using hx
  have he := widthExponentialMonomial_fubini hp 1 (by fun_prop)
    (Eventually.of_forall fun _ => zero_le_one) hi
  norm_num only [Nat.factorial, Nat.cast_one, one_mul] at he
  have he' : (∫ u in Ioi 0, u * scalarRadialLine a M m u ^ 2) =
      ∫ p, scalarWidthPairMoment 0 p ∂σ.prod σ := by
    calc
      _ = ∫ u in Ioi 0, ∫ p, widthExponentialMonomial 1 (fun _ => 1) p u ∂σ.prod σ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro u hu
        dsimp only
        rw [scalarRadialLine_eq_laplace ha.le hm hu.le M, positive_laplace_zero_square_density]
      _ = _ := by simpa only [scalarWidthPairMoment, pow_zero] using he
  rw [he']
  unfold scalarLaplaceCoefficient positiveLaplaceCoeff oqedScalarLaplaceMeasure
  rw [scalarLaplace_moment_as_width_pair _ hm]
  norm_num only [pow_zero, Nat.factorial, Nat.cast_one, one_mul, div_one]
  rfl

theorem scalarInvariant_zero_coefficient_radial {a M m : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) :
    scalarInvariantCoefficient a M m 0 =
      ((16 * Real.pi ^ 2)⁻¹ * ∫ u in Ioi 0, u * scalarRadialLine a M m u ^ 2 : ℝ) := by
  rw [scalarInvariantCoefficient_as_laplace ha hM hm, scalarLaplace_zero_coefficient_radial ha hM hm]

end UV
