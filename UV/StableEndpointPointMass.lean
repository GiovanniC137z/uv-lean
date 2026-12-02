import UV.GeneralStableLaw
import UV.FiniteHeatMixture

/-! The stretched-exponential endpoint `r = 1` is the actual point mass at
one, including uniqueness among finite nonnegative representing laws.
The positive-argument transforms of the constructed stable laws are also
extended to the source endpoint `u = 0` using their proved total mass. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal

namespace UV

theorem stableEndpoint_laplace_integrable (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun τ : ℝ => exp (-τ * u)) ρ := by
  apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
  have hτ : ∀ᵐ τ ∂ρ, 0 ≤ τ := by simpa only [ae_iff, not_le] using hneg
  filter_upwards [hτ] with τ hτ
  rw [Real.norm_of_nonneg (exp_nonneg _)]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ) hu)

/-- The first two Laplace values force zero variance of `exp(-τ)`, hence
the law is concentrated at the actual point `τ = 1`. -/
theorem laplace_two_values_determine_dirac_one (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hneg : ρ (Iio 0) = 0)
    (h1 : laplace ρ 1 = exp (-1)) (h2 : laplace ρ 2 = exp (-2)) :
    ρ = Measure.dirac (1 : ℝ) := by
  let c : ℝ := exp (-1)
  have hi1 : Integrable (fun τ : ℝ => exp (-τ)) ρ := by
    simpa only [mul_one] using stableEndpoint_laplace_integrable ρ hneg (u := 1) (by norm_num)
  have hi2 := stableEndpoint_laplace_integrable ρ hneg (u := 2) (by norm_num)
  have hI1 : (∫ τ : ℝ, exp (-τ) ∂ρ) = c := by simpa only [laplace, mul_one, c] using h1
  have hI2 : (∫ τ : ℝ, exp (-τ * 2) ∂ρ) = exp (-2) := h2
  have he (τ : ℝ) : (exp (-τ) - c) ^ 2 =
      exp (-τ * 2) - 2 * c * exp (-τ) + c ^ 2 := by
    have hpow : exp (-τ * 2) = exp (-τ) ^ 2 := by
      rw [pow_two, ← exp_add]
      congr 1
      ring
    rw [hpow]
    ring
  have hfun : (fun τ : ℝ => (exp (-τ) - c) ^ 2) =
      (fun τ : ℝ => exp (-τ * 2) - 2 * c * exp (-τ) + c ^ 2) := funext he
  have hisq : Integrable (fun τ : ℝ => (exp (-τ) - c) ^ 2) ρ := by
    rw [hfun]
    exact (hi2.sub (hi1.const_mul (2 * c))).add (integrable_const (c ^ 2))
  have hc2 : exp (-2) = c ^ 2 := by
    dsimp only [c]
    rw [pow_two, ← exp_add]
    norm_num
  have hzero : (∫ τ : ℝ, (exp (-τ) - c) ^ 2 ∂ρ) = 0 := by
    have hadd := integral_add (hi2.sub (hi1.const_mul (2 * c))) (integrable_const (c ^ 2))
    simp only [Pi.sub_apply] at hadd
    rw [hfun, hadd,
      integral_sub hi2 (hi1.const_mul (2 * c)), integral_const_mul, integral_const,
      hI1, hI2, hc2]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    ring
  have hsupport : ∀ᵐ τ ∂ρ, τ ∈ ({1} : Set ℝ) := by
    have hz := (integral_eq_zero_iff_of_nonneg (fun τ : ℝ => sq_nonneg (exp (-τ) - c)) hisq).mp hzero
    filter_upwards [hz] with τ hτ
    have heq : exp (-τ) = exp (-1) := sub_eq_zero.mp (sq_eq_zero_iff.mp hτ)
    have harg := exp_injective heq
    have ht : τ = 1 := by linarith
    exact ht
  have hres := Measure.restrict_eq_self_of_ae_mem hsupport
  have hmass : ρ {1} = 1 := by
    have h := congrArg (fun μ : Measure ℝ => μ univ) hres
    simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter, measure_univ] using h
  calc
    ρ = ρ.restrict {1} := hres.symm
    _ = ρ {1} • Measure.dirac 1 := Measure.restrict_singleton ρ 1
    _ = Measure.dirac 1 := by rw [hmass, one_smul]

theorem stable_r_one_representing_law_unique (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0)
    (hrep : ∀ u : ℝ, 0 < u → laplace ρ u = exp (-(u ^ (1 : ℝ)))) :
    ρ = Measure.dirac (1 : ℝ) := by
  have hmass := stretched_laplace_total_mass ρ zero_lt_one hneg hrep
  haveI : IsProbabilityMeasure ρ := ⟨(ENNReal.toReal_eq_one_iff (ρ univ)).mp hmass⟩
  apply laplace_two_values_determine_dirac_one ρ hneg
  · simpa only [rpow_one] using hrep 1 zero_lt_one
  · simpa only [rpow_one] using hrep 2 (by norm_num)

theorem stable_r_one_point_mass_transform (u : ℝ) :
    laplace (Measure.dirac (1 : ℝ)) u = exp (-(u ^ (1 : ℝ))) := by
  rw [heatDirac_laplace, rpow_one]
  congr 1
  ring

theorem stable_r_one_point_mass_inverseMoment (β : ℝ) :
    inverseMoment (Measure.dirac (1 : ℝ)) β = 1 := by
  rw [heatDirac_inverseMoment (by norm_num : (0 : ℝ) < 1)]
  simp

theorem stretched_laplace_nonnegative_argument (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {r : ℝ} (hr : 0 < r) (hneg : ρ (Iio 0) = 0)
    (hrep : ∀ u : ℝ, 0 < u → laplace ρ u = exp (-(u ^ r)))
    {u : ℝ} (hu : 0 ≤ u) : laplace ρ u = exp (-(u ^ r)) := by
  rcases hu.eq_or_lt with rfl | hu
  · have hmass := stretched_laplace_total_mass ρ hr hneg hrep
    simpa only [laplace, mul_zero, exp_zero, integral_const, smul_eq_mul, mul_one,
      zero_rpow hr.ne', neg_zero] using hmass
  · exact hrep u hu

theorem general_stable_law_nonnegative_transform {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ (Iio 0) = 0 ∧
      ∀ u : ℝ, 0 ≤ u → laplace ρ u = exp (-(u ^ r)) := by
  obtain ⟨ρ, hρ, hneg, hrep⟩ := stretched_exponential_representing_measure hr hr1
  letI := hρ
  exact ⟨ρ, hρ, hneg, fun u hu => stretched_laplace_nonnegative_argument ρ hr hneg hrep hu⟩

end UV
