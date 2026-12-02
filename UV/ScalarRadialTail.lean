import UV.ScalarTube
import UV.RadialEndpointExpansion

/-! Exact omitted radial envelope and the certified complex scalar-bubble
truncation error throughout the original massive tube. -/
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal

namespace UV

def radialExponentialTailPolynomial (b R : ℝ) : ℝ :=
  R ^ 3 / b + 3 * R ^ 2 / b ^ 2 + 6 * R / b ^ 3 + 6 / b ^ 4

theorem radial_exponential_cubic_tail {b R : ℝ} (hb : 0 < b) (hR : 0 ≤ R) :
    (∫ r : ℝ in Ioi R, r ^ 3 * Real.exp (-(b * r))) =
      Real.exp (-(b * R)) * radialExponentialTailPolynomial b R := by
  let f : ℝ → ℝ := fun r => -(Real.exp (-(b * r)) * radialExponentialTailPolynomial b r)
  have hd (r : ℝ) : HasDerivAt f (r ^ 3 * Real.exp (-(b * r))) r := by
    have hp : HasDerivAt (radialExponentialTailPolynomial b)
        (3 * r ^ 2 / b + 6 * r / b ^ 2 + 6 / b ^ 3) r := by
      unfold radialExponentialTailPolynomial
      convert ((((hasDerivAt_id r).pow 3).div_const b).add
        ((((hasDerivAt_id r).pow 2).const_mul 3).div_const (b^2))).add
        (((hasDerivAt_id r).const_mul 6).div_const (b^3)) |>.add_const (6 / b^4) using 1
      dsimp only [id_eq]
      ring
    have he := (((hasDerivAt_id r).const_mul (-b)).exp.mul hp).neg
    convert he using 1
    · funext x
      dsimp [f]
      rw [neg_mul]
    · dsimp only [id_eq]
      rw [neg_mul]
      unfold radialExponentialTailPolynomial
      field_simp
      ring
  have hz (n : ℕ) : Filter.Tendsto (fun r : ℝ => r ^ n * Real.exp (-(b * r)))
      Filter.atTop (nhds 0) := by
    simpa only [Real.rpow_natCast, neg_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) b hb
  have hf : Filter.Tendsto f Filter.atTop (nhds 0) := by
    have ht := ((((hz 3).div_const b).add (((hz 2).const_mul 3).div_const (b^2))).add
      (((hz 1).const_mul 6).div_const (b^3))).add (((hz 0).const_mul 6).div_const (b^4))
    convert ht.neg using 1
    · funext r
      dsimp [f, radialExponentialTailPolynomial]
      simp only [pow_zero, one_mul, pow_one]
      ring
    · simp
  have hi := (radial_exponential_nat_moment_integrable hb 3).mono_set
    (Ioi_subset_Ioi hR)
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hd r) hi hf
  simpa only [f, zero_sub, neg_neg] using hh

end UV
