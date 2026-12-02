import UV.FractionalLaplaceKernel

/-! The complete positive-moment range for any actual stable representing law.
The law's total mass is derived from its Laplace transform. Tonelli's fractional
moment identity includes divergent moments, so the threshold is not assumed. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
namespace UV

def stablePositiveMoment (ρ : Measure ℝ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ τ : ℝ, ENNReal.ofReal (τ ^ p) ∂ρ

theorem finite_nonnegative_laplace_zero (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) :
    Tendsto (laplace ρ) (𝓝[>] (0 : ℝ)) (𝓝 (ρ.real univ)) := by
  have hp : ∀ᵐ τ ∂ρ, 0 ≤ τ := by rw [ae_iff]; simpa only [not_le] using hneg
  have hlim : Tendsto (fun u : ℝ => ∫ τ : ℝ, exp (-τ * u) ∂ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ _τ : ℝ, (1 : ℝ) ∂ρ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _τ : ℝ => (1 : ℝ))
    · exact Eventually.of_forall (fun _ => by fun_prop)
    · filter_upwards [self_mem_nhdsWithin] with u hu
      filter_upwards [hp] with τ hτ
      rw [Real.norm_of_nonneg (exp_nonneg _)]
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ) hu.le)
    · exact integrable_const _
    · exact Eventually.of_forall (fun τ => by
        have hc : Continuous (fun u : ℝ => exp (-τ * u)) := by fun_prop
        simpa only [mul_zero, exp_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  simpa only [laplace, integral_const, smul_eq_mul, mul_one] using hlim

theorem stretched_laplace_total_mass (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {r : ℝ} (hr : 0 < r) (hneg : ρ (Iio 0) = 0)
    (hrep : ∀ u : ℝ, 0 < u → laplace ρ u = exp (-(u ^ r))) :
    ρ.real univ = 1 := by
  have hc : Continuous (fun u : ℝ => exp (-(u ^ r))) :=
    (Real.continuous_rpow_const hr.le).neg.rexp
  have ht : Tendsto (laplace ρ) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hh : Tendsto (fun u : ℝ => exp (-(u ^ r))) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa only [zero_rpow hr.ne', neg_zero, exp_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (hrep u hu).symm
  exact tendsto_nhds_unique (finite_nonnegative_laplace_zero ρ hneg) ht

theorem laplace_probability_deficit (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hmass : ρ.real univ = 1) {u : ℝ} (hu : 0 ≤ u) :
    (∫⁻ τ : ℝ, ENNReal.ofReal (1 - exp (-τ * u)) ∂ρ) =
      ENNReal.ofReal (1 - laplace ρ u) := by
  have hp : ∀ᵐ τ ∂ρ, 0 ≤ τ := by rw [ae_iff]; simpa only [not_le] using hneg
  have hi : Integrable (fun τ : ℝ => exp (-τ * u)) ρ := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    filter_upwards [hp] with τ hτ
    rw [Real.norm_of_nonneg (exp_nonneg _)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ) hu)
  have hn : ∀ᵐ τ ∂ρ, 0 ≤ 1 - exp (-τ * u) := by
    filter_upwards [hp] with τ hτ
    exact sub_nonneg.mpr (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ) hu))
  have hh := ofReal_integral_eq_lintegral_ofReal ((integrable_const (1 : ℝ)).sub hi) hn
  simp only [Pi.sub_apply] at hh
  rw [← hh, integral_sub (integrable_const (1 : ℝ)) hi, integral_const]
  simp only [smul_eq_mul, mul_one, hmass, laplace]

theorem stretched_laplace_fractionalMoment (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {p r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r)
    (hneg : ρ (Iio 0) = 0)
    (hrep : ∀ u : ℝ, 0 < u → laplace ρ u = exp (-(u ^ r))) :
    (∫⁻ u : ℝ in Ioi 0, ENNReal.ofReal (fractionalLaplaceKernel p r u)) =
      ENNReal.ofReal (fractionalLaplaceConstant p) * stablePositiveMoment ρ p := by
  have hmass := stretched_laplace_total_mass ρ hr hneg hrep
  have hzero := (stretched_laplace_source_inverseMoments ρ hr hneg hrep).1
  have hτ : ∀ᵐ τ ∂ρ, 0 < τ := ae_positive_of_support_no_atom ρ hneg hzero
  calc
    _ = ∫⁻ u : ℝ in Ioi 0, ∫⁻ τ : ℝ,
        ENNReal.ofReal (u ^ (-p - 1)) * ENNReal.ofReal (1 - exp (-τ * u)) ∂ρ := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro u hu
      dsimp only
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        laplace_probability_deficit ρ hneg hmass hu.le, hrep u hu,
        ← ENNReal.ofReal_mul (rpow_nonneg hu.le _)]
      unfold fractionalLaplaceKernel
      congr 1
      ring
    _ = ∫⁻ τ : ℝ, (∫⁻ u : ℝ in Ioi 0,
        ENNReal.ofReal (u ^ (-p - 1)) * ENNReal.ofReal (1 - exp (-τ * u))) ∂ρ := by
      rw [lintegral_lintegral_swap (by fun_prop)]
    _ = ∫⁻ τ : ℝ, ENNReal.ofReal (fractionalLaplaceConstant p) *
        ENNReal.ofReal (τ ^ p) ∂ρ := by
      apply lintegral_congr_ae
      filter_upwards [hτ] with τ hτpos
      have he : (∫⁻ u : ℝ in Ioi 0,
          ENNReal.ofReal (u ^ (-p - 1)) * ENNReal.ofReal (1 - exp (-τ * u))) =
          ∫⁻ u : ℝ in Ioi 0, ENNReal.ofReal ((1 - exp (-τ * u)) * u ^ (-p - 1)) := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro u hu
        dsimp only
        rw [← ENNReal.ofReal_mul (rpow_nonneg hu.le _), mul_comm]
      rw [he, fractionalLaplace_scaled_lintegral hp hp1 hτpos]
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem stretched_laplace_positiveMoment_lt_one_iff (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {p r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r)
    (hneg : ρ (Iio 0) = 0)
    (hrep : ∀ u : ℝ, 0 < u → laplace ρ u = exp (-(u ^ r))) :
    stablePositiveMoment ρ p < ∞ ↔ p < r := by
  have he := stretched_laplace_fractionalMoment ρ hp hp1 hr hneg hrep
  have hC : ENNReal.ofReal (fractionalLaplaceConstant p) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (fractionalLaplaceConstant_pos hp hp1)).ne'
  have hfinite : ENNReal.ofReal (fractionalLaplaceConstant p) * stablePositiveMoment ρ p < ∞ ↔
      stablePositiveMoment ρ p < ∞ := by
    constructor
    · intro h
      rcases ENNReal.mul_lt_top_iff.mp h with h | h | h
      · exact h.2
      · exact False.elim (hC h)
      · rw [h]
        exact ENNReal.zero_lt_top
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  have hi : (∫⁻ u : ℝ in Ioi 0, ENNReal.ofReal (fractionalLaplaceKernel p r u)) < ∞ ↔
      IntegrableOn (fractionalLaplaceKernel p r) (Ioi 0) := by
    rw [lt_top_iff_ne_top]
    apply lintegral_ofReal_ne_top_iff_integrable
    · have hm : Measurable (fractionalLaplaceKernel p r) := by
        unfold fractionalLaplaceKernel
        fun_prop
      exact hm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact fractionalLaplaceKernel_nonneg p r hu.le
  rw [← hfinite, ← he, hi, fractionalLaplaceKernel_integrable_iff hp hr]

theorem stablePositiveMoment_mono_order (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    stablePositiveMoment ρ q ≤ ρ univ + stablePositiveMoment ρ p := by
  have hp : ∀ᵐ τ ∂ρ, 0 ≤ τ := by rw [ae_iff]; simpa only [not_le] using hneg
  calc
    _ ≤ ∫⁻ τ : ℝ, (1 : ℝ≥0∞) + ENNReal.ofReal (τ ^ p) ∂ρ := by
      apply lintegral_mono_ae
      filter_upwards [hp] with τ hτ
      have hpoint : τ ^ q ≤ 1 + τ ^ p := by
        by_cases hτ1 : τ ≤ 1
        · exact (rpow_le_one hτ hτ1 hq.le).trans (le_add_of_nonneg_right (rpow_nonneg hτ _))
        · exact (rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hτ1)) hqp).trans
            (le_add_of_nonneg_left zero_le_one)
      have h := ENNReal.ofReal_le_ofReal hpoint
      rwa [ENNReal.ofReal_add zero_le_one (rpow_nonneg hτ _), ENNReal.ofReal_one] at h
    _ = _ := by rw [lintegral_add_left measurable_const]; simp [stablePositiveMoment]

/-- Every positive order is included: finiteness exactly below r, divergence
at r and above. The actual representing law is the only law premise. -/
theorem stretched_laplace_positiveMoment_iff (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (hr1 : r < 1)
    (hneg : ρ (Iio 0) = 0)
    (hrep : ∀ u : ℝ, 0 < u → laplace ρ u = exp (-(u ^ r))) :
    stablePositiveMoment ρ p < ∞ ↔ p < r := by
  by_cases hp1 : p < 1
  · exact stretched_laplace_positiveMoment_lt_one_iff ρ hp hp1 hr hneg hrep
  · have hpr : r ≤ p := hr1.le.trans (not_lt.mp hp1)
    constructor
    · intro hi
      have hri : stablePositiveMoment ρ r < ∞ :=
        (stablePositiveMoment_mono_order ρ hneg hr hpr).trans_lt
          (ENNReal.add_lt_top.mpr ⟨measure_lt_top ρ univ, hi⟩)
      have hrr := (stretched_laplace_positiveMoment_lt_one_iff ρ hr hr1 hr hneg hrep).mp hri
      exact False.elim (lt_irrefl r hrr)
    · intro h
      exact False.elim (not_lt_of_ge hpr h)

end UV
