import UV.GlobalConvergence
import Mathlib.MeasureTheory.Integral.Gamma

/-! The general positive Laplace--Mellin inverse-moment identity and its
stretched-exponential evaluation (`eq:stable-inverse-moments`). All moment
identities first use nonnegative extended integrals. A supplied representing
law is distinguished from the separate existence theorem for stable laws. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Topology

namespace UV

theorem gamma_laplace_lintegral {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    (∫⁻ z : ℝ in Ioi 0, ENNReal.ofReal (z ^ (β - 1)) *
      ENNReal.ofReal (exp (-τ * z))) =
      ENNReal.ofReal (Gamma β) * ENNReal.ofReal (τ ^ (-β)) := by
  have hi : IntegrableOn (fun z : ℝ => z ^ (β - 1) * exp (-τ * z)) (Ioi 0) := by
    simpa only [Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := β - 1)
        (b := τ) (by linarith) le_rfl hτ)
  have he : (∫ z : ℝ in Ioi 0, z ^ (β - 1) * exp (-τ * z)) =
      τ ^ (-β) * Gamma β := by
    simpa only [Real.rpow_one, sub_add_cancel, div_one, one_div_one, mul_one] using
      (integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := β - 1)
        (b := τ) zero_lt_one (by linarith) hτ)
  have hh : (∫⁻ z : ℝ in Ioi 0, ENNReal.ofReal (z ^ (β - 1)) *
      ENNReal.ofReal (exp (-τ * z))) =
      ∫⁻ z : ℝ in Ioi 0, ENNReal.ofReal (z ^ (β - 1) * exp (-τ * z)) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro z hz
    exact (ENNReal.ofReal_mul (Real.rpow_nonneg hz.le _)).symm
  rw [hh, ← ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact mul_nonneg (Real.rpow_nonneg hz.le _) (exp_nonneg _)), he,
    ENNReal.ofReal_mul (Real.rpow_nonneg hτ.le _), mul_comm]

/-- Tonelli's exact inverse-moment identity for any sigma-finite positive law,
including divergent moments. The positive-axis transform uses the repository's
existing `positiveLaplace` definition. -/
theorem laplace_mellin_inverseMoment (ρ : Measure ℝ) [SFinite ρ]
    {β : ℝ} (hβ : 0 < β) :
    (∫⁻ z : ℝ in Ioi 0, ENNReal.ofReal (z ^ (β - 1)) * positiveLaplace ρ z) =
      ENNReal.ofReal (Gamma β) * inverseMoment ρ β := by
  unfold positiveLaplace inverseMoment
  conv_lhs => simp only [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap (by fun_prop)]
  calc
    _ = ∫⁻ τ : ℝ in Ioi 0,
        ENNReal.ofReal (Gamma β) * ENNReal.ofReal (τ ^ (-β)) ∂ρ := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro τ hτ
      exact gamma_laplace_lintegral hβ hτ
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Gamma evaluation with integrability proved for every positive stretched
exponent, including the source range below one. -/
theorem stretched_mellin_integrable {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    IntegrableOn (fun z : ℝ => z ^ (β - 1) * exp (-(z ^ r))) (Ioi 0) := by
  let f : ℝ → ℝ := fun y => y ^ (β / r - 1) * exp (-y)
  have hf : IntegrableOn f (Ioi 0) := by
    simpa only [f, Real.rpow_one, neg_one_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := β / r - 1)
        (b := 1) (by have := div_pos hβ hr; linarith) le_rfl zero_lt_one)
  have hcomp := (integrableOn_Ioi_comp_rpow_iff f hr.ne').mpr hf
  have he : IntegrableOn (fun z : ℝ => r * (z ^ (β - 1) * exp (-(z ^ r))))
      (Ioi 0) := by
    apply hcomp.congr_fun _ measurableSet_Ioi
    intro z hz
    dsimp only [f]
    rw [abs_of_pos hr, smul_eq_mul, ← Real.rpow_mul hz.le,
      ← mul_assoc, ← mul_assoc, mul_assoc r, ← Real.rpow_add hz]
    congr 2
    field_simp
    ring
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hr.ne') _).mp he

theorem stretched_mellin_integral {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    (∫ z : ℝ in Ioi 0, z ^ (β - 1) * exp (-(z ^ r))) =
      Gamma (β / r) / r := by
  simpa only [sub_add_cancel, one_div, div_eq_mul_inv, mul_one, mul_comm] using
    (integral_rpow_mul_exp_neg_rpow (p := r) (q := β - 1) hr (by linarith))

theorem stretched_mellin_lintegral {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    (∫⁻ z : ℝ in Ioi 0, ENNReal.ofReal (z ^ (β - 1)) *
      ENNReal.ofReal (exp (-(z ^ r)))) = ENNReal.ofReal (Gamma (β / r) / r) := by
  calc
    _ = ∫⁻ z : ℝ in Ioi 0, ENNReal.ofReal (z ^ (β - 1) * exp (-(z ^ r))) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro z hz
      exact (ENNReal.ofReal_mul (Real.rpow_nonneg hz.le _)).symm
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (stretched_mellin_integrable hβ hr)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
            exact mul_nonneg (Real.rpow_nonneg hz.le _) (exp_nonneg _)),
        stretched_mellin_integral hβ hr]

/-- The exact arbitrary-order formula for any positive stable representing
law. This proves the moment calculation, without assuming its finiteness. -/
theorem stretched_laplace_inverseMoment (ρ : Measure ℝ) [SFinite ρ]
    {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hrep : ∀ z : ℝ, 0 < z → positiveLaplace ρ z = ENNReal.ofReal (exp (-(z ^ r)))) :
    inverseMoment ρ β = ENNReal.ofReal (Gamma (β / r) / (r * Gamma β)) := by
  have h := laplace_mellin_inverseMoment ρ hβ
  have he : (∫⁻ z : ℝ in Ioi 0,
      ENNReal.ofReal (z ^ (β - 1)) * positiveLaplace ρ z) =
      ENNReal.ofReal (Gamma (β / r) / r) := by
    rw [← stretched_mellin_lintegral hβ hr]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro z hz
    dsimp only
    rw [hrep z hz]
  rw [he] at h
  have hg := Gamma_pos_of_pos hβ
  apply (ENNReal.mul_right_inj (ne_of_gt (ENNReal.ofReal_pos.mpr hg))
    ENNReal.ofReal_ne_top).mp
  rw [← h, ← ENNReal.ofReal_mul hg.le]
  congr 1
  field_simp

theorem stretched_laplace_all_inverseMoments_finite (ρ : Measure ℝ) [SFinite ρ]
    {r : ℝ} (hr : 0 < r)
    (hrep : ∀ z : ℝ, 0 < z → positiveLaplace ρ z = ENNReal.ofReal (exp (-(z ^ r)))) :
    ∀ β : ℝ, 0 < β → inverseMoment ρ β < ∞ := by
  intro β hβ
  rw [stretched_laplace_inverseMoment ρ hβ hr hrep]
  exact ENNReal.ofReal_lt_top

/-- Decay of the actual Laplace transform rules out an atom at zero; this
condition is derived rather than appended to the stable-law hypotheses. -/
theorem laplace_decay_no_atom_zero (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0)
    (hdecay : Tendsto (laplace ρ) atTop (𝓝 0)) : ρ {0} = 0 := by
  have hp : ∀ᵐ τ ∂ρ, 0 ≤ τ := by
    rw [ae_iff]
    simpa only [not_le] using hneg
  have hb (z : ℝ) (hz : 0 ≤ z) : ρ {0} ≤ ENNReal.ofReal (laplace ρ z) := by
    have hi : Integrable (fun τ : ℝ => exp (-τ * z)) ρ := by
      apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
      filter_upwards [hp] with τ hτ
      rw [Real.norm_of_nonneg (exp_nonneg _)]
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ) hz)
    unfold laplace
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun τ => exp_nonneg _)]
    calc
      _ = ∫⁻ τ : ℝ in {0}, ENNReal.ofReal (exp (-τ * z)) ∂ρ := by simp
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hlim : Tendsto (fun z : ℝ => ENNReal.ofReal (laplace ρ z)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hdecay
  apply le_antisymm _ (zero_le _)
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
  exact hb z hz

theorem stretched_exponential_tendsto_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun z : ℝ => exp (-(z ^ r))) atTop (𝓝 0) := by
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_rpow_atTop hr))

/-- The source formula for the actual finite positive representing measure.
All inverse-moment orders are allowed; no atom or moment finiteness premise
is supplied. Existence of the representing law remains a distinct question. -/
theorem stretched_laplace_source_inverseMoments (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {r : ℝ} (hr : 0 < r) (hneg : ρ (Iio 0) = 0)
    (hrep : ∀ z : ℝ, 0 < z → laplace ρ z = exp (-(z ^ r))) :
    ρ {0} = 0 ∧ ∀ β : ℝ, 0 < β →
      inverseMoment ρ β = ENNReal.ofReal (Gamma (β / r) / (r * Gamma β)) ∧
      inverseMoment ρ β < ∞ := by
  have hdecay : Tendsto (laplace ρ) atTop (𝓝 0) := by
    apply (stretched_exponential_tendsto_zero hr).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    exact (hrep z hz).symm
  have hzero := laplace_decay_no_atom_zero ρ hneg hdecay
  have hp (z : ℝ) (hz : 0 < z) :
      positiveLaplace ρ z = ENNReal.ofReal (exp (-(z ^ r))) := by
    rw [positiveLaplace_eq_ofReal_laplace ρ hneg hzero hz.le, hrep z hz]
  refine ⟨hzero, fun β hβ => ?_⟩
  exact ⟨stretched_laplace_inverseMoment ρ hβ hr hp,
    stretched_laplace_all_inverseMoments_finite ρ hr hp β hβ⟩

end UV
