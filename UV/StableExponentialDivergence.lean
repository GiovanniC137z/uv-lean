import UV.StablePositiveMomentRange

/-! The stable row's empty positive exponential-moment domain follows from
its genuinely divergent first moment, for every exponent between zero and one. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal
namespace UV

theorem stretched_laplace_exponential_not_integrable (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {r b : ℝ} (hr : 0 < r) (hr1 : r < 1) (hb : 0 < b)
    (hneg : ρ (Iio 0) = 0)
    (hrep : ∀ u : ℝ, 0 < u → laplace ρ u = exp (-(u ^ r))) :
    ¬ Integrable (fun τ : ℝ => exp (b * τ)) ρ := by
  intro hi
  have hp : ∀ᵐ τ ∂ρ, 0 ≤ τ := by rw [ae_iff]; simpa only [not_le] using hneg
  have hm : Integrable (fun τ : ℝ => τ) ρ := by
    apply (hi.div_const b).mono' (by fun_prop)
    filter_upwards [hp] with τ hτ
    rw [Real.norm_of_nonneg hτ]
    apply (le_div_iff₀ hb).mpr
    have hh := add_one_le_exp (b * τ)
    nlinarith
  have hfinite : stablePositiveMoment ρ 1 < ∞ := by
    unfold stablePositiveMoment
    simp only [rpow_one]
    exact (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hp).mpr hm |>.lt_top
  have h := (stretched_laplace_positiveMoment_iff ρ zero_lt_one hr hr1 hneg hrep).mp hfinite
  exact not_lt_of_ge hr1.le h

theorem stretched_laplace_exponential_infinite (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {r b : ℝ} (hr : 0 < r) (hr1 : r < 1) (hb : 0 < b)
    (hneg : ρ (Iio 0) = 0)
    (hrep : ∀ u : ℝ, 0 < u → laplace ρ u = exp (-(u ^ r))) :
    (∫⁻ τ : ℝ, ENNReal.ofReal (exp (b * τ)) ∂ρ) = ∞ := by
  by_contra hn
  have hi := (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (Eventually.of_forall (fun τ : ℝ => exp_nonneg (b * τ)))).mp hn
  exact stretched_laplace_exponential_not_integrable ρ hr hr1 hb hneg hrep hi

end UV
