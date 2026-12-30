import UV.MarginalProfileIntegral

/-! Exact pushforward of a four-dimensional marginal propagator pair
under the signed projection x = c u, c ≠ 0. -/
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal
namespace UV.Marginal

abbrev Plane := ℝ × UV.DetectedMark.Transverse
def pair (k : Plane) := 1/(1+k.1^2+‖k.2‖^2)^2
def leg (c x : ℝ) := π^2/√(c^2+x^2)

theorem leg_shift {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    |c⁻¹| * (π^2/√(1+(x/c)^2)) = leg c x := by
  have ha : 0 < |c| := abs_pos.mpr hc
  rw [leg,abs_inv,show 1+(x/c)^2=(c^2+x^2)/c^2 by field_simp,
    sqrt_div (by positivity),sqrt_sq_eq_abs]
  field_simp

theorem leg_fits {c : ℝ} (hc : c ≠ 0) : Fits (leg c) 0 := by
  have ha := abs_pos.mpr hc
  refine ⟨by unfold leg;fun_prop,π^2/(1+|c|),π^2*(1+1/|c|),by positivity,by positivity,?_⟩
  intro x
  have ht : 0 < √(c^2+x^2) := by positivity
  have h1 : |c| ≤ √(c^2+x^2) := by
    rw [←sqrt_sq_eq_abs];exact sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h2 : |x| ≤ √(c^2+x^2) := by
    rw [←sqrt_sq_eq_abs];exact sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have h3 : √(c^2+x^2) ≤ |c|+|x| := by
    nlinarith [sq_abs c,sq_abs x,sq_sqrt (by positivity : 0 ≤ c^2+x^2),
      mul_nonneg (abs_nonneg c) (abs_nonneg x),abs_nonneg x]
  rw [profile,pow_zero,size,leg]
  constructor
  · field_simp
    nlinarith [abs_nonneg x]
  field_simp
  nlinarith

theorem fiber (u : ℝ) :
    (∫⁻ v : UV.DetectedMark.Transverse, ENNReal.ofReal (pair (u,v))) =
    ENNReal.ofReal (π^2 / √(1+u^2)) := by
  have e := UV.DetectedMark.transverse_integral (by positivity : 0 < 1+u^2)
  have i : Integrable (fun v : UV.DetectedMark.Transverse => 1/(1+u^2+‖v‖^2)^2) := by
    by_contra h
    have : (0:ℝ) < π^2 / √(1+u^2) := by positivity
    exact this.ne ((integral_undef h).symm.trans e)
  rw [←e,ofReal_integral_eq_lintegral_ofReal i (.of_forall fun v => by
    change (0:ℝ) ≤ 1/(1+u^2+‖v‖^2)^2; positivity)]
  rfl

theorem leg_density {c : ℝ} (hc : c ≠ 0) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ k : Plane, ENNReal.ofReal (pair k) * g (c*k.1)) =
    ∫⁻ x : ℝ, ENNReal.ofReal (leg c x) * g x := by
  let G := fun x => ENNReal.ofReal (π^2/√(1+(x/c)^2)) * g x
  have hm : Measurable G := by unfold G;fun_prop
  have e : (∫⁻ u : ℝ, G (c*u)) = ∫⁻ x : ℝ, ENNReal.ofReal (leg c x) * g x := by
    have h := lintegral_map (μ:=(volume : Measure ℝ)) hm
      (show Measurable (fun u : ℝ => c • u) by fun_prop)
    rw [Measure.map_addHaar_smul volume hc,Module.finrank_self,pow_one,lintegral_smul_measure,
      smul_eq_mul] at h
    simp only [smul_eq_mul] at h
    rw [←h,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun x => by
      rw [←leg_shift hc,ENNReal.ofReal_mul (abs_nonneg _),mul_assoc]
  rw [←e]
  change (∫⁻ k, ENNReal.ofReal (pair k)*g (c*k.1) ∂(volume : Measure ℝ).prod volume) = _
  rw [lintegral_prod _ (by apply Measurable.aemeasurable;unfold pair;fun_prop)]
  refine lintegral_congr (fun u => ?_)
  simp only
  rw [lintegral_mul_const _ (by unfold pair; fun_prop),fiber]
  unfold G
  rw [mul_div_cancel_left₀ _ hc]

end UV.Marginal
