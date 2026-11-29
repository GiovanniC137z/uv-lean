import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Two spectral Jensen bounds for the positive singlet cycle majorant. -/

noncomputable section
open Set MeasureTheory Real
namespace UV.RadialSinglet

private theorem inverse_power_convex {rate d : ℝ} (hrate : 0 < rate) (hd : 0 < d) :
    ConvexOn ℝ (Ici rate) (fun x : ℝ => x ^ (-d)) := by
  have hp {x : ℝ} (hx : x ∈ interior (Ici rate)) : 0 < x :=
    hrate.trans_le (interior_subset hx)
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici rate)
    (f' := fun x => -d * x ^ (-d-1)) (f'' := fun x => -d * ((-d-1) * x ^ (-d-1-1)))
  · intro x hx
    exact (hasDerivAt_rpow_const (p := -d) (Or.inl (hrate.trans_le hx).ne')).continuousAt.continuousWithinAt
  · intro x hx
    exact (hasDerivAt_rpow_const (Or.inl (hp hx).ne')).hasDerivWithinAt
  · intro x hx
    exact ((hasDerivAt_rpow_const (p := -d-1) (Or.inl (hp hx).ne')).const_mul (-d)).hasDerivWithinAt
  · intro x hx
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hd.le)
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (rpow_nonneg (hp hx).le _))

/-- The resolvent Jensen estimate for any normalized spectral law of a
nonnegative generator with finite first moment, including continuous laws. -/
theorem resolvent_spectral_jensen (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {rate d : ℝ} (hrate : 0 < rate) (hd : 0 < d)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ x) (hmean : Integrable (fun x : ℝ => x) μ) :
    (rate + ∫ x : ℝ, x ∂μ)^(-d) ≤ ∫ x : ℝ, (rate+x)^(-d) ∂μ := by
  have base : Integrable (fun x : ℝ => rate + x) μ := (integrable_const rate).add hmean
  have stay : ∀ᵐ x ∂μ, rate+x ∈ Ici rate := hpos.mono fun x hx => le_add_of_nonneg_right hx
  have hi : Integrable (fun x : ℝ => (rate+x)^(-d)) μ := by
    apply (integrable_const (rate^(-d))).mono' (((measurable_const.add measurable_id).pow_const (-d)).aestronglyMeasurable)
    filter_upwards [stay] with x hx
    change ‖(rate+x)^(-d)‖ ≤ rate^(-d)
    rw [Real.norm_of_nonneg (rpow_nonneg (hrate.le.trans hx) _)]
    exact rpow_le_rpow_of_exponent_nonpos hrate hx (neg_nonpos.mpr hd.le)
  have hj := (inverse_power_convex hrate hd).map_integral_le
    (fun x hx => (hasDerivAt_rpow_const (p := -d) (Or.inl (hrate.trans_le hx).ne')).continuousAt.continuousWithinAt)
    isClosed_Ici stay base hi
  simpa [integral_add (integrable_const rate) hmean] using hj

/-- The annular mass and kinetic constants give the required one-slot
lower exponent with an explicit positive prefactor. -/
theorem annular_resolvent_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {rate d C a m : ℝ} (hrate : 0 < rate) (hd : 0 < d) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ x) (hi : Integrable (fun x : ℝ => x) μ)
    (henergy : ∫ x : ℝ, x ∂μ ≤ C*rate) (hmass : a*rate^2 ≤ m) :
    a*(1+C)^(-d)*rate^(2-d) ≤ m * ∫ x : ℝ, (rate+x)^(-d) ∂μ := by
  have he : 0 ≤ ∫ x : ℝ, x ∂μ := integral_nonneg_of_ae hpos
  have hmin : ((1+C)*rate)^(-d) ≤ (rate+∫ x : ℝ, x ∂μ)^(-d) :=
    rpow_le_rpow_of_exponent_nonpos (by linarith) (by linarith) (neg_nonpos.mpr hd.le)
  have hb := hmin.trans (resolvent_spectral_jensen μ hrate hd hpos hi)
  have hm : 0 ≤ m := (mul_nonneg ha (sq_nonneg _)).trans hmass
  have h := mul_le_mul hmass hb (rpow_nonneg (by positivity) _) hm
  rw [mul_rpow (by positivity) hrate.le] at h
  rw [sub_eq_add_neg,rpow_add hrate, rpow_two]
  linarith only [h]

/-- The second Jensen step applies to the spectral measure of the unit
test for the positive slot operator itself. -/
theorem cycle_spectral_power_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (j : ℕ) {b : ℝ} (hb : 0 ≤ b) (hpos : ∀ᵐ x ∂μ, 0 ≤ x)
    (hi : Integrable (fun x : ℝ => x) μ) (hp : Integrable (fun x : ℝ => x^j) μ)
    (h : b ≤ ∫ x : ℝ, x ∂μ) : b^j ≤ ∫ x : ℝ, x^j ∂μ := by
  have cv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ => x^j) := convexOn_pow j
  have hjensen := cv.map_integral_le (μ := μ) (continuous_id.pow j).continuousOn isClosed_Ici
    hpos hi hp
  exact (pow_le_pow_left₀ hb h j).trans hjensen

end UV.RadialSinglet
