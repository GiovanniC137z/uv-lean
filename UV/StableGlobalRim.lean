import UV.StableLocalDiscontinuity

/-! Global stable-half rim limits, including the spacelike region and branch
endpoint, and actual dominated convergence away from the massive pole. -/

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology
namespace UV

def stableGlobalRim (a η s : ℝ) : ℂ :=
  if 0 ≤ s then exp (I * (η * a * Real.sqrt s : ℝ))
  else (Real.exp (-a * Real.sqrt (-s)) : ℂ)

def stableGlobalIntegrand (a c η ε : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  localResolvent η ε x * exp (-(a : ℂ) * principalSqrt (-shellComplexPoint c η ε x)) * ψ x

def stableGlobalRegulatedPair (a c η ε : ℝ) (ψ : ℝ → ℂ) : ℂ :=
  ∫ x : ℝ, stableGlobalIntegrand a c η ε ψ x

def globalPrincipalValue (R : ℝ) (f : ℝ → ℂ) : ℂ :=
  localPrincipalValue R f + ∫ x : ℝ in (Icc (-R) R)ᶜ, (x : ℂ)⁻¹ * f x

theorem stable_numerator_norm_le_one {a : ℝ} (ha : 0 ≤ a) (z : ℂ) :
    ‖exp (-(a : ℂ) * principalSqrt z)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  apply Real.exp_le_one_iff.mpr
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (principalSqrt_re_nonneg z)

theorem stableGlobalRim_norm_le_one {a : ℝ} (ha : 0 ≤ a) (η s : ℝ) :
    ‖stableGlobalRim a η s‖ ≤ 1 := by
  unfold stableGlobalRim
  split_ifs
  · simp [Complex.norm_exp]
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (Real.sqrt_nonneg _))

theorem stableGlobalRim_measurable (a η : ℝ) : Measurable (stableGlobalRim a η) := by
  unfold stableGlobalRim
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) (by fun_prop) (by fun_prop)

theorem stableGlobalRim_difference (a s : ℝ) :
    stableGlobalRim a 1 s - stableGlobalRim a (-1) s =
      (2 * I) * (Real.sin (a * Real.sqrt s) : ℂ) := by
  by_cases hs : 0 ≤ s
  · simp only [stableGlobalRim, if_pos hs]
    rw [stable_half_coefficient_phase a s (by norm_num : (1 : ℝ)^2 = 1),
      stable_half_coefficient_phase a s (by norm_num : (-1 : ℝ)^2 = 1)]
    push_cast
    ring
  · simp [stableGlobalRim, hs, Real.sqrt_eq_zero_of_nonpos (le_of_lt (lt_of_not_ge hs))]

theorem stable_sine_theta (a s : ℝ) :
    Real.sin (a * Real.sqrt s) = if 0 < s then Real.sin (a * Real.sqrt s) else 0 := by
  by_cases hs : 0 < s
  · simp [hs]
  · simp [hs, Real.sqrt_eq_zero_of_nonpos (not_lt.mp hs)]

theorem stableGlobalRim_tendsto (a s : ℝ) {η : ℝ} (hη : η ^ 2 = 1) :
    Tendsto (fun ε : ℝ => exp (-(a : ℂ) *
      principalSqrt (-((s : ℂ) + I * (η * ε : ℝ))))) (𝓝[>] 0)
      (𝓝 (stableGlobalRim a η s)) := by
  by_cases hs : 0 ≤ s
  · simpa only [stableGlobalRim, if_pos hs] using stable_half_coefficient_rim a hs hη
  · have hsneg : s < 0 := lt_of_not_ge hs
    have hbase : 0 < (-(s : ℂ)).re := by simpa using neg_pos.mpr hsneg
    have hz : Tendsto (fun ε : ℝ => -((s : ℂ) + I * (η * ε : ℝ))) (𝓝[>] 0)
        (𝓝 (-(s : ℂ))) := by
      have h : Continuous (fun ε : ℝ => -((s : ℂ) + I * (η * ε : ℝ))) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have ht := (Complex.continuous_exp.tendsto _).comp
      ((((principalSqrt_differentiableAt hbase).continuousAt.tendsto).comp hz).const_mul (-(a : ℂ)))
    have he : exp (-(a : ℂ) * principalSqrt (-(s : ℂ))) = stableGlobalRim a η s := by
      rw [stableGlobalRim, if_neg hs]
      rw [show -(s : ℂ) = ((-s : ℝ) : ℂ) from (Complex.ofReal_neg s).symm,
        principalSqrt_ofReal (neg_nonneg.mpr hsneg.le)]
      simp only [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    rwa [he] at ht

theorem localResolvent_tail_bound {R : ℝ} (hR : 0 < R) (η ε : ℝ) {x : ℝ}
    (hx : x ∈ (Icc (-R) R)ᶜ) : ‖localResolvent η ε x‖ ≤ 1 / R := by
  have hRx : R < |x| := lt_of_not_ge (fun h => hx (abs_le.mp h))
  have hn : R ≤ ‖(x : ℂ) + I * (η * ε : ℝ)‖ := by
    have h := Complex.abs_re_le_norm ((x : ℂ) + I * (η * ε : ℝ))
    exact hRx.le.trans (by simpa using h)
  rw [localResolvent, norm_inv, ← one_div]
  exact one_div_le_one_div_of_le hR hn

theorem localResolvent_regulator_bound {η ε : ℝ} (hη : η ^ 2 = 1) (hε : 0 < ε) (x : ℝ) :
    ‖localResolvent η ε x‖ ≤ 1 / ε := by
  have hηabs : |η| = 1 := by rcases sq_eq_one_iff.mp hη with h | h <;> simp [h]
  have hn : ε ≤ ‖(x : ℂ) + I * (η * ε : ℝ)‖ := by
    have h := Complex.abs_im_le_norm ((x : ℂ) + I * (η * ε : ℝ))
    simpa [abs_mul, hηabs, abs_of_pos hε] using h
  rw [localResolvent, norm_inv, ← one_div]
  exact one_div_le_one_div_of_le hε hn

theorem stableGlobalIntegrand_integrable {a : ℝ} (ha : 0 ≤ a) (c : ℝ)
    {η ε : ℝ} (hη : η ^ 2 = 1) (hε : 0 < ε) {ψ : ℝ → ℂ}
    (hψ : Integrable ψ) : Integrable (stableGlobalIntegrand a c η ε ψ) := by
  apply (hψ.norm.div_const ε).mono'
  · exact (((localResolvent_continuous (by intro h; simp [h] at hη) hε.ne').aestronglyMeasurable).mul
      ((Complex.measurable_exp.comp (measurable_const.mul
        (principalSqrt_measurable.comp (by unfold shellComplexPoint; fun_prop)))).aestronglyMeasurable)).mul
          hψ.aestronglyMeasurable
  · exact Eventually.of_forall (fun x => by
      unfold stableGlobalIntegrand
      rw [norm_mul, norm_mul]
      have h := mul_le_mul (localResolvent_regulator_bound hη hε x)
        (stable_numerator_norm_le_one ha (-shellComplexPoint c η ε x)) (norm_nonneg _) (by positivity : 0 ≤ 1 / ε)
      simpa only [mul_one, div_eq_mul_inv, mul_comm] using
        mul_le_mul_of_nonneg_right h (norm_nonneg (ψ x)))

theorem stableGlobalRim_tail_integrable {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (c η : ℝ)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) :
    IntegrableOn (fun x : ℝ => (x : ℂ)⁻¹ * stableGlobalRim a η (c + x) * ψ x) (Icc (-R) R)ᶜ := by
  apply (hψ.norm.div_const R).integrableOn.mono'
  · exact (((by fun_prop : Measurable (fun x : ℝ => (x : ℂ)⁻¹)).aestronglyMeasurable).mul
      ((stableGlobalRim_measurable a η).comp (by fun_prop)).aestronglyMeasurable).mul
        hψ.aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
    rw [norm_mul, norm_mul]
    have hb : ‖(x : ℂ)⁻¹‖ ≤ 1 / R := by
      simpa only [localResolvent, mul_zero, Complex.ofReal_zero, add_zero] using
        localResolvent_tail_bound hR η 0 hx
    have h := mul_le_mul hb (stableGlobalRim_norm_le_one ha η (c + x)) (norm_nonneg _) (by positivity : 0 ≤ 1 / R)
    simpa only [mul_one, div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right h (norm_nonneg (ψ x))

theorem stableGlobal_tail_tendsto {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (c : ℝ)
    {η : ℝ} (hη : η ^ 2 = 1) {ψ : ℝ → ℂ} (hψ : Integrable ψ) :
    Tendsto (fun ε : ℝ => ∫ x : ℝ in (Icc (-R) R)ᶜ, stableGlobalIntegrand a c η ε ψ x)
      (𝓝[>] 0) (𝓝 (∫ x : ℝ in (Icc (-R) R)ᶜ,
        (x : ℂ)⁻¹ * stableGlobalRim a η (c + x) * ψ x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => ‖ψ x‖ / R)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (stableGlobalIntegrand_integrable ha c hη hε hψ).aestronglyMeasurable.restrict
  · exact Eventually.of_forall (fun ε => by
      filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
      unfold stableGlobalIntegrand
      rw [norm_mul, norm_mul]
      have h := mul_le_mul (localResolvent_tail_bound hR η ε hx)
        (stable_numerator_norm_le_one ha (-shellComplexPoint c η ε x)) (norm_nonneg _) (by positivity : 0 ≤ 1 / R)
      simpa only [mul_one, div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right h (norm_nonneg (ψ x)))
  · exact (hψ.norm.div_const R).integrableOn
  · filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
    have hx0 : x ≠ 0 := by intro h; subst x; exact hx (by constructor <;> linarith)
    have hk : Tendsto (fun ε : ℝ => localResolvent η ε x) (𝓝[>] 0) (𝓝 ((x : ℂ)⁻¹)) := by
      have hc : Continuous (fun ε : ℝ => (x : ℂ) + I * (η * ε : ℝ)) := by fun_prop
      have he := ((hc.tendsto 0).mono_left (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)).inv₀
        (by simpa using (Complex.ofReal_ne_zero.mpr hx0))
      simpa only [mul_zero, Complex.ofReal_zero, add_zero, localResolvent] using he
    exact (hk.mul (stableGlobalRim_tendsto a (c + x) hη)).mul_const (ψ x)

end UV
