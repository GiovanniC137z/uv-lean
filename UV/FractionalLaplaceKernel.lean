import UV.LaplaceMellinMoments
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Fractional Laplace moments are controlled by a positive integrable kernel.
Both the convergence threshold and the scaling constant are derived here. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
namespace UV

def fractionalLaplaceKernel (p r u : ℝ) : ℝ :=
  (1 - exp (-(u ^ r))) * u ^ (-p - 1)

def fractionalLaplaceConstant (p : ℝ) : ℝ :=
  ∫ u : ℝ in Ioi 0, fractionalLaplaceKernel p 1 u

theorem fractionalLaplaceKernel_nonneg (p r : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ fractionalLaplaceKernel p r u := by
  unfold fractionalLaplaceKernel
  exact mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (rpow_nonneg hu r))))
    (rpow_nonneg hu _)

theorem fractionalLaplaceKernel_near_bounds {p r u : ℝ}
    (hr : 0 < r) (hu : 0 < u) (hu1 : u ≤ 1) :
    exp (-1) * u ^ (r - p - 1) ≤ fractionalLaplaceKernel p r u ∧
      fractionalLaplaceKernel p r u ≤ u ^ (r - p - 1) := by
  have hy : 0 < u ^ r := rpow_pos_of_pos hu r
  have hy1 : u ^ r ≤ 1 := rpow_le_one hu.le hu1 hr.le
  have hupper : 1 - exp (-(u ^ r)) ≤ u ^ r := by
    have h := add_one_le_exp (-(u ^ r))
    linarith
  have hproduct : (1 + u ^ r) * exp (-(u ^ r)) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (u ^ r)) (exp_nonneg (-(u ^ r)))
    rw [← exp_add] at h
    simpa only [add_neg_cancel, exp_zero, add_comm] using h
  have hlower : exp (-1) * u ^ r ≤ 1 - exp (-(u ^ r)) := by
    have he : exp (-1) ≤ exp (-(u ^ r)) := exp_le_exp.mpr (by linarith)
    have h := mul_le_mul_of_nonneg_right he hy.le
    nlinarith [hproduct]
  have he : u ^ r * u ^ (-p - 1) = u ^ (r - p - 1) := by
    rw [← rpow_add hu]
    congr 1
    ring
  constructor
  · have h := mul_le_mul_of_nonneg_right hlower (rpow_nonneg hu.le (-p - 1))
    rwa [mul_assoc, he] at h
  · have h := mul_le_mul_of_nonneg_right hupper (rpow_nonneg hu.le (-p - 1))
    rwa [he] at h

theorem fractionalLaplaceKernel_integrable_iff {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    IntegrableOn (fractionalLaplaceKernel p r) (Ioi 0) ↔ p < r := by
  constructor
  · intro hi
    have hn := hi.mono_set (Ioo_subset_Ioi_self : Ioo (0 : ℝ) 1 ⊆ Ioi 0)
    have hiPow : IntegrableOn (fun u : ℝ => u ^ (r - p - 1)) (Ioo 0 1) := by
      apply (hn.const_mul (exp 1)).mono' (by fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_of_nonneg (rpow_nonneg hu.1.le _)]
      have h := mul_le_mul_of_nonneg_left
        (fractionalLaplaceKernel_near_bounds (p := p) hr hu.1 hu.2.le).1 (exp_nonneg 1)
      rw [← mul_assoc, ← exp_add] at h
      norm_num at h
      exact h
    have he := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mp hiPow
    linarith
  · intro hpr
    have hn : IntegrableOn (fractionalLaplaceKernel p r) (Ioo 0 1) := by
      apply ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr
        (by linarith : -1 < r - p - 1)).mono' (by
        change AEStronglyMeasurable (fractionalLaplaceKernel p r) _
        unfold fractionalLaplaceKernel
        fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_of_nonneg (fractionalLaplaceKernel_nonneg p r hu.1.le)]
      exact (fractionalLaplaceKernel_near_bounds hr hu.1 hu.2.le).2
    have ht : IntegrableOn (fractionalLaplaceKernel p r) (Ioi 1) := by
      apply (integrableOn_Ioi_rpow_of_lt (by linarith : -p - 1 < -1)
        (by norm_num : (0 : ℝ) < 1)).mono' (by
        change AEStronglyMeasurable (fractionalLaplaceKernel p r) _
        unfold fractionalLaplaceKernel
        fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := lt_trans zero_lt_one hu
      rw [Real.norm_of_nonneg (fractionalLaplaceKernel_nonneg p r hu0.le)]
      unfold fractionalLaplaceKernel
      exact mul_le_of_le_one_left (rpow_nonneg hu0.le _) (by linarith [exp_pos (-(u ^ r))])
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
    exact ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hn).union ht

theorem fractionalLaplaceConstant_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 < fractionalLaplaceConstant p := by
  unfold fractionalLaplaceConstant
  apply (integral_pos_iff_support_of_nonneg_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact fractionalLaplaceKernel_nonneg p 1 hu.le)
    ((fractionalLaplaceKernel_integrable_iff hp zero_lt_one).mpr hp1)).mpr
  have hs : Ioo (0 : ℝ) 1 ⊆ Function.support (fractionalLaplaceKernel p 1) := by
    intro u hu
    apply ne_of_gt
    unfold fractionalLaplaceKernel
    apply mul_pos
    · exact sub_pos.mpr (exp_lt_one_iff.mpr (by simpa using neg_neg_of_pos hu.1))
    · exact rpow_pos_of_pos hu.1 _
  have hvol : 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioo 0 1) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]
    simp
  exact hvol.trans_le (measure_mono hs)

theorem fractionalLaplace_scaled_integrable {p τ : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hτ : 0 < τ) :
    IntegrableOn (fun u : ℝ => (1 - exp (-τ * u)) * u ^ (-p - 1)) (Ioi 0) := by
  have hc := (integrableOn_Ioi_comp_mul_left_iff (fractionalLaplaceKernel p 1) 0 hτ).mpr
    (by simpa only [mul_zero] using (fractionalLaplaceKernel_integrable_iff hp zero_lt_one).mpr hp1)
  apply (hc.const_mul (τ ^ (p + 1))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  unfold fractionalLaplaceKernel
  rw [rpow_one, mul_rpow hτ.le hu0.le,
    show -p - 1 = -(p + 1) by ring, rpow_neg hτ.le]
  have hn : τ ^ (p + 1) ≠ 0 := (rpow_pos_of_pos hτ _).ne'
  field_simp

theorem fractionalLaplace_scaled_integral {p τ : ℝ}
    (_hp : 0 < p) (_hp1 : p < 1) (hτ : 0 < τ) :
    (∫ u : ℝ in Ioi 0, (1 - exp (-τ * u)) * u ^ (-p - 1)) =
      τ ^ p * fractionalLaplaceConstant p := by
  have he : ∀ u ∈ Ioi (0 : ℝ),
      (1 - exp (-τ * u)) * u ^ (-p - 1) =
        τ ^ (p + 1) * fractionalLaplaceKernel p 1 (τ * u) := by
    intro u hu
    have hu0 : 0 < u := hu
    unfold fractionalLaplaceKernel
    rw [rpow_one, mul_rpow hτ.le hu0.le,
      show -p - 1 = -(p + 1) by ring, rpow_neg hτ.le]
    have hn : τ ^ (p + 1) ≠ 0 := (rpow_pos_of_pos hτ _).ne'
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
    integral_comp_mul_left_Ioi _ 0 hτ]
  simp only [mul_zero, smul_eq_mul, fractionalLaplaceConstant]
  rw [rpow_add hτ, rpow_one]
  field_simp

theorem fractionalLaplace_scaled_lintegral {p τ : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hτ : 0 < τ) :
    (∫⁻ u : ℝ in Ioi 0, ENNReal.ofReal ((1 - exp (-τ * u)) * u ^ (-p - 1))) =
      ENNReal.ofReal (fractionalLaplaceConstant p) * ENNReal.ofReal (τ ^ p) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (fractionalLaplace_scaled_integrable hp hp1 hτ)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith [show 0 < u from hu])))
          (rpow_nonneg hu.le _)), fractionalLaplace_scaled_integral hp hp1 hτ,
    ENNReal.ofReal_mul (rpow_nonneg hτ.le _), mul_comm]

end UV
