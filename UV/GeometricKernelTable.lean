import UV.KernelCounterexample
import UV.Gap

/-! The remaining geometric-law entries of the kernel comparison table:
the actual inverse-moment series, the sharp exponential-moment domain,
and the complete pole locus of its matched meromorphic continuation. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Topology

namespace UV

def gappedGeometricExponentialMoment (ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ τ, ENNReal.ofReal (Real.exp (ε * τ)) ∂gappedGeometricMeasure

theorem gappedGeometric_exponential_moment_series (ε : ℝ) :
    gappedGeometricExponentialMoment ε =
      ∑' n : ℕ, ENNReal.ofReal (Real.exp ε / 2) ^ (n + 1) := by
  unfold gappedGeometricExponentialMoment gappedGeometricMeasure
  rw [lintegral_sum_measure]
  apply tsum_congr
  intro n
  rw [lintegral_smul_measure, lintegral_dirac]
  simp only [smul_eq_mul]
  have he : Real.exp (ε * ((n + 1 : ℕ) : ℝ)) = Real.exp ε ^ (n + 1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he, ENNReal.ofReal_pow (Real.exp_nonneg ε),
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num only [ENNReal.ofReal_ofNat]
  rw [div_eq_mul_inv, mul_pow]
  exact mul_comm _ _

theorem gappedGeometric_exponential_ratio_lt_one (ε : ℝ) :
    ENNReal.ofReal (Real.exp ε / 2) < 1 ↔ ε < Real.log 2 := by
  rw [ENNReal.ofReal_lt_one, div_lt_one (by norm_num : (0 : ℝ) < 2)]
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_lt_exp]
  rw [Real.log_exp]

theorem gappedGeometric_exponential_moment_finite_iff (ε : ℝ) :
    gappedGeometricExponentialMoment ε < ∞ ↔ ε < Real.log 2 := by
  rw [gappedGeometric_exponential_moment_series, ENNReal.tsum_geometric_add_one]
  have hq0 : ENNReal.ofReal (Real.exp ε / 2) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  constructor
  · intro hfin
    by_contra hε
    have hq : 1 ≤ ENNReal.ofReal (Real.exp ε / 2) :=
      le_of_not_gt (mt (gappedGeometric_exponential_ratio_lt_one ε).mp hε)
    rw [tsub_eq_zero_of_le hq, ENNReal.inv_zero, ENNReal.mul_top hq0] at hfin
    exact (lt_irrefl ∞) hfin
  · intro hε
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr
        ((gappedGeometric_exponential_ratio_lt_one ε).mpr hε)))

theorem gappedGeometric_exponential_moment_infinite {ε : ℝ} (hε : Real.log 2 ≤ ε) :
    gappedGeometricExponentialMoment ε = ∞ := by
  apply top_unique
  by_contra h
  have hfin : gappedGeometricExponentialMoment ε < ∞ := lt_of_not_ge h
  exact (not_lt_of_ge hε) ((gappedGeometric_exponential_moment_finite_iff ε).mp hfin)

theorem gappedGeometric_exponential_integrable_iff (ε : ℝ) :
    Integrable (fun τ : ℝ => Real.exp (ε * τ)) gappedGeometricMeasure ↔ ε < Real.log 2 := by
  rw [← gappedGeometric_exponential_moment_finite_iff ε]
  unfold gappedGeometricExponentialMoment
  rw [← hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun τ => Real.exp_nonneg (ε * τ))]
  exact and_iff_right (by fun_prop : AEStronglyMeasurable
    (fun τ : ℝ => Real.exp (ε * τ)) gappedGeometricMeasure)

theorem gappedGeometric_exponential_moment_domain :
    {ε : ℝ | 0 < ε ∧ gappedGeometricExponentialMoment ε < ∞} = Ioo 0 (Real.log 2) := by
  ext ε
  simp only [mem_setOf_eq, gappedGeometric_exponential_moment_finite_iff, mem_Ioo]

theorem gappedGeometric_inverse_power_integrable {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun τ : ℝ => τ ^ (-β)) gappedGeometricMeasure := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [gappedGeometricMeasure_support] with τ hτ
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hτ) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos hτ (neg_nonpos.mpr hβ)

/-- The series is an actual convergent sum of the atomic integrals. -/
theorem gappedGeometric_inverse_moment_hasSum {β : ℝ} (hβ : 0 ≤ β) :
    HasSum (fun n : ℕ => ((2 : ℝ) ^ (n + 1))⁻¹ *
      (((n + 1 : ℕ) : ℝ) ^ (-β)))
      (∫ τ : ℝ, τ ^ (-β) ∂gappedGeometricMeasure) := by
  have h := hasSum_integral_measure (gappedGeometric_inverse_power_integrable hβ)
  change HasSum (fun n : ℕ => ∫ τ : ℝ, τ ^ (-β)
      ∂(((2 : ℝ≥0∞)⁻¹) ^ (n + 1) • Measure.dirac ((n + 1 : ℕ) : ℝ))) _ at h
  simpa only [integral_smul_measure, integral_dirac, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, inv_pow] using h

theorem gappedGeometric_inverse_moment_series {β : ℝ} (hβ : 0 ≤ β) :
    inverseMoment gappedGeometricMeasure β =
      ENNReal.ofReal (∑' n : ℕ, ((2 : ℝ) ^ (n + 1))⁻¹ *
        (((n + 1 : ℕ) : ℝ) ^ (-β))) := by
  have hrestrict : gappedGeometricMeasure.restrict (Ioi 0) = gappedGeometricMeasure :=
    Measure.restrict_eq_self_of_ae_mem (gappedGeometricMeasure_support.mono
      fun τ hτ => show τ ∈ Ioi 0 from zero_lt_one.trans_le hτ)
  rw [inverseMoment, hrestrict, (gappedGeometric_inverse_moment_hasSum hβ).tsum_eq]
  symm
  apply ofReal_integral_eq_lintegral_ofReal (gappedGeometric_inverse_power_integrable hβ)
  filter_upwards [gappedGeometricMeasure_support] with τ hτ
  exact Real.rpow_nonneg (zero_le_one.trans hτ) _

theorem gappedGeometric_inverse_moment_finite {β : ℝ} (hβ : 0 ≤ β) :
    inverseMoment gappedGeometricMeasure β < ∞ :=
  positive_gap_inverseMoment_finite gappedGeometricMeasure (by norm_num : (0 : ℝ) < 1)
    gappedGeometricMeasure_support hβ

theorem gappedGeometric_denominator_zero_iff (z : ℂ) :
    2 * Complex.exp z - 1 = 0 ↔ ∃ n : ℤ, z = gappedGeometricPole n := by
  have hbase : Complex.exp (-(Real.log 2 : ℂ)) = (1 / 2 : ℂ) := by
    rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  constructor
  · intro hz
    have he : Complex.exp z = Complex.exp (-(Real.log 2 : ℂ)) := by
      rw [hbase]
      linear_combination hz / 2
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
    exact ⟨n, hn⟩
  · rintro ⟨n, rfl⟩
    exact gappedGeometricPole_denominator n

/-- The displayed lattice is the whole singularity set, not just a list
of examples. Each listed point is an actual pole by the imported order theorem. -/
theorem gappedGeometric_analytic_iff_avoids_poles (z : ℂ) :
    AnalyticAt ℂ gappedGeometricContinuation z ↔ ∀ n : ℤ, z ≠ gappedGeometricPole n := by
  constructor
  · intro ha n hn
    subst z
    exact gappedGeometricPole_not_analytic n ha
  · intro hn
    have hd : 2 * Complex.exp z - 1 ≠ 0 := by
      intro hz
      obtain ⟨n, he⟩ := (gappedGeometric_denominator_zero_iff z).mp hz
      exact hn n he
    exact (gappedGeometricDenominator_analytic z).inv hd

end UV
