import UV.PowerKernelMeasure

/-! The actual radial integral and both endpoint evaluations in
`eq:J-limits`. The limit at zero quadratic damping is proved by dominated
convergence; the separate erfc closed formula is not assumed. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace UV

def effectiveRadialJ (u a : ℝ) : ℝ :=
  ∫ r : ℝ in Ioi 0, r ^ 3 * Real.exp (-u * r ^ 2 - a * r)

theorem effectiveRadialJ_integrable {u a : ℝ} (hu : 0 ≤ u) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => r ^ 3 * Real.exp (-u * r ^ 2 - a * r)) (Ioi 0) := by
  have hi := (gammaCore_integrable_iff (b := a) (s := 3) ha).mpr (by norm_num)
  simp only [Real.rpow_ofNat] at hi
  apply hi.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 < r := hr
  rw [Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hu (sq_nonneg r)])

theorem effectiveRadialJ_zero_linear {u : ℝ} (hu : 0 < u) :
    effectiveRadialJ u 0 = 1 / (2 * u ^ 2) := by
  have hg := integral_rpow_mul_exp_neg_mul_rpow
    (p := 2) (q := 3) (b := u) (by norm_num) (by norm_num) hu
  have hΓ : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  norm_num only [Real.rpow_two, Real.rpow_natCast] at hg
  norm_num [hΓ, Real.rpow_neg hu.le] at hg
  simpa [effectiveRadialJ, div_eq_mul_inv, mul_comm] using hg

theorem effectiveRadialJ_zero_quadratic {a : ℝ} (ha : 0 < a) :
    effectiveRadialJ 0 a = 6 / a ^ 4 := by
  have hg := integral_rpow_mul_exp_neg_mul_rpow
    (p := 1) (q := 3) (b := a) (by norm_num) (by norm_num) ha
  have hΓ : Real.Gamma (4 : ℝ) = 6 := by
    rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  norm_num [hΓ, Real.rpow_neg ha.le] at hg
  simpa [effectiveRadialJ, div_eq_mul_inv, mul_comm] using hg

/-- The small-u endpoint is an actual right limit of the defining integral. -/
theorem effectiveRadialJ_tendsto_zero_quadratic {a : ℝ} (ha : 0 < a) :
    Tendsto (fun u : ℝ => effectiveRadialJ u a) (𝓝[>] 0) (𝓝 (6 / a ^ 4)) := by
  rw [← effectiveRadialJ_zero_quadratic ha]
  unfold effectiveRadialJ
  apply tendsto_integral_filter_of_dominated_convergence
    (fun r : ℝ => r ^ 3 * Real.exp (-a * r))
  · exact Eventually.of_forall (fun _ => by fun_prop)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    have hu0 : 0 < u := hu
    rw [Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hu0.le (sq_nonneg r)])
  · have hi := (gammaCore_integrable_iff (b := a) (s := 3) ha).mpr (by norm_num)
    simpa only [Real.rpow_ofNat] using hi
  · exact Eventually.of_forall (fun r => by
      have hc : ContinuousAt (fun u : ℝ => r ^ 3 * Real.exp (-u * r ^ 2 - a * r)) 0 := by
        fun_prop
      exact hc.tendsto.mono_left nhdsWithin_le_nhds)

end UV
