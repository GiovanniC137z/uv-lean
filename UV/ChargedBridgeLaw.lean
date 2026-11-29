import UV.ChargedBridgeMoment

/-! Finiteness of the returned duration moment under an arbitrary shared
midpoint law carried by (0,1]. The common factor e^(−L)/(2π) is retained. -/

noncomputable section
open Set MeasureTheory Real
open scoped ENNReal
namespace UV.ChargedBridge

def shortReturn (a r : ℝ) : ℝ≥0∞ :=
  ∫⁻ L in Ioo (0:ℝ) 1, ENNReal.ofReal (L^(-a)*wilsonNormalReturnDensity r L)

theorem short_clock_return_bounds (a r : ℝ) :
    ENNReal.ofReal (exp (-1)/(2*π)) * shortClockMass a r ≤ shortReturn a r ∧
    shortReturn a r ≤ ENNReal.ofReal ((2*π)⁻¹) * shortClockMass a r := by
  unfold shortClockMass shortReturn
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have eq (L : ℝ) (hL : 0 < L) :
      L^(-a)*wilsonNormalReturnDensity r L =
        (exp (-L)/(2*π))*(L^(-1-a)*exp (-(r^2/L))) := by
    rw [wilson_marked_return_density r hL,rpow_sub hL,rpow_neg_one,rpow_neg hL.le,
      sub_eq_add_neg,exp_add]; ring
  have comp (L : ℝ) (hL : L ∈ Ioo (0:ℝ) 1) :
      exp (-1)/(2*π) ≤ exp (-L)/(2*π) ∧ exp (-L)/(2*π) ≤ (2*π)⁻¹ := by
    constructor
    · exact div_le_div_of_nonneg_right (exp_le_exp.2 (neg_le_neg hL.2.le)) (by positivity)
    · rw [←one_div]
      exact div_le_div_of_nonneg_right (exp_le_one_iff.2 (neg_nonpos.mpr hL.1.le)) (by positivity)
  constructor <;> apply setLIntegral_mono' measurableSet_Ioo <;> intro L hL <;> dsimp only
  · rw [eq _ hL.1, ←ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (comp _ hL).1
      (mul_nonneg (rpow_nonneg hL.1.le _) (exp_pos _).le))
  · rw [eq _ hL.1, ←ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (comp _ hL).2
      (mul_nonneg (rpow_nonneg hL.1.le _) (exp_pos _).le))

/-- Uniform two-sided comparison before averaging the midpoint, including
the constant lower gamma tail and the entire free normal return density. -/
theorem short_return_comparison {a : ℝ} (ha : 0 < a) :
    ∃ c C : ℝ≥0∞, c ≠ 0 ∧ C < ⊤ ∧ ∀ r ∈ Ioc (0:ℝ) 1,
      c * ENNReal.ofReal (r^(-2*a)) ≤ shortReturn a r ∧
      shortReturn a r ≤ C * ENNReal.ofReal (r^(-2*a)) := by
  let l := ENNReal.ofReal (exp (-1)/(2*π))
  let u := ENNReal.ofReal ((2*π)⁻¹)
  have h := upperGammaMass_bounds ha (r := 1) ⟨zero_lt_one,le_rfl⟩
  refine ⟨l*upperGammaMass a 1,u*ENNReal.ofReal (Gamma a),
    mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) h.1.ne',
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,?_⟩
  intro r hr
  obtain ⟨_,hl,hh⟩ := upperGammaMass_bounds ha hr
  obtain ⟨hlo,hhi⟩ := short_clock_return_bounds a r
  rw [short_clock_gamma a hr.1] at hlo hhi
  constructor
  · apply le_trans _ hlo
    rw [mul_assoc,mul_comm (upperGammaMass a 1)]
    exact mul_le_mul_left' (mul_le_mul_left' hl _) _
  · apply hhi.trans
    rw [mul_assoc,mul_comm (ENNReal.ofReal (Gamma a))]
    exact mul_le_mul_left' (mul_le_mul_left' hh _) _

/-- The n-photon duration moment below one is finite iff the midpoint law
has the n-th inverse distance moment. The positive half-order a may be real. -/
theorem shared_midpoint_iff (μ : Measure ℝ) (hμ : ∀ᵐ r ∂μ, r ∈ Ioc (0:ℝ) 1)
    {a : ℝ} (ha : 0 < a) :
    (∫⁻ r, shortReturn a r ∂μ) < ⊤ ↔
      (∫⁻ r, ENNReal.ofReal (r^(-2*a)) ∂μ) < ⊤ := by
  obtain ⟨c,C,hc,hC,h⟩ := short_return_comparison ha
  let F := fun r : ℝ => ENNReal.ofReal (r^(-2*a))
  have hF : Measurable F := by unfold F; fun_prop
  have lo : c*(∫⁻ r, F r ∂μ) ≤ ∫⁻ r, shortReturn a r ∂μ := by
    rw [←lintegral_const_mul _ hF]
    exact lintegral_mono_ae (hμ.mono fun r hr => (h r hr).1)
  have hi : (∫⁻ r, shortReturn a r ∂μ) ≤ C*(∫⁻ r, F r ∂μ) := by
    rw [←lintegral_const_mul _ hF]
    exact lintegral_mono_ae (hμ.mono fun r hr => (h r hr).2)
  constructor
  · intro hf
    by_contra! htop
    change ⊤ ≤ ∫⁻ r, F r ∂μ at htop
    rw [top_unique htop,ENNReal.mul_top hc] at lo
    exact hf.not_ge lo
  · exact fun hf => hi.trans_lt (ENNReal.mul_lt_top hC hf)

end UV.ChargedBridge
