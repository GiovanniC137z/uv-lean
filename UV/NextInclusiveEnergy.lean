import UV.NextInclusiveHistory

/-! Stationary squared differences in one real readout direction and the spectral
first moment. The phase need not be known a priori to lie in the form domain. -/
noncomputable section
namespace UV.Inclusive
open MeasureTheory Real Set Filter
open scoped ENNReal Topology

def heatDifference (s x : ℝ) := (1 - exp (-(s*x))) / s

theorem heatDifference_tendsto (x : ℝ) :
    Tendsto (fun s => heatDifference s x) (𝓝[>] 0) (𝓝 x) := by
  have h : HasDerivAt (fun t : ℝ => 1 - exp (-(t*x))) x 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const x).neg.exp).const_sub 1)
  have H := (hasDerivAt_iff_tendsto_slope_zero.mp h).mono_left (nhdsGT_le_nhdsNE _)
  simpa [heatDifference,div_eq_inv_mul] using H

def phase (a : ℝ) := Complex.exp ((a:ℂ)*Complex.I)

theorem phase_diff (x y L : ℝ) :
    ‖phase (L*x)-phase (L*y)‖^2 ≤ L^2*(x-y)^2 := by
  unfold phase
  rw [LocalLaws.loop_phase, ←mul_sub,←mul_pow]
  set a := L*(x-y)
  have e : cos a = cos (a/2)^2 - sin (a/2)^2 := by
    simpa only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.cos_two_mul' (a/2)
  have hs := sq_le_sq.mpr (Real.abs_sin_le_abs (x := a/2))
  nlinarith [Real.sin_sq_add_cos_sq (a/2)]

variable {Y : Type*} [MeasurableSpace Y]

def phaseEnergy (P : ℝ → Measure (Y × Y)) (f : Y → ℝ) (L s : ℝ) :=
  ∫⁻ z, ENNReal.ofReal (‖phase (L*f z.1)-phase (L*f z.2)‖^2/(2*s)) ∂P s

def realEnergy (P : ℝ → Measure (Y × Y)) (f : Y → ℝ) (s : ℝ) :=
  ∫⁻ z, ENNReal.ofReal ((f z.1-f z.2)^2/(2*s)) ∂P s

/-- Here P s is the stationary pair law, f = Q · f and η = Qᵀ M Q. Only the
real readout has an assumed form limit. The spectral input is at positive times. -/
theorem first_moment (P : ℝ → Measure (Y × Y)) (f : Y → ℝ) (ν : Measure ℝ)
    {L η : ℝ} (hη : 0 ≤ η) (supp : ∀ᵐ x ∂ν, 0 ≤ x)
    (realForm : Tendsto (realEnergy P f) (𝓝[>] 0) (𝓝 (ENNReal.ofReal η)))
    (spectral : ∀ s, 0 < s → phaseEnergy P f L s =
      ∫⁻ x, ENNReal.ofReal (heatDifference s x) ∂ν) :
    Integrable (fun x => x) ν ∧ (∫ x, x ∂ν) ≤ L^2 * η := by
  let t := fun n : ℕ => 1/((n:ℝ)+1)
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have ht0 : Tendsto t atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall ht⟩
  let F := fun (n : ℕ) (x : ℝ) => ENNReal.ofReal (heatDifference (t n) x)
  have hF (x : ℝ) : liminf (fun n => F n x) atTop = ENNReal.ofReal x :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((heatDifference_tendsto x).comp ht0)).liminf_eq
  have h := lintegral_liminf_le (μ := ν) (f := F)
    (by intro n; unfold F heatDifference; fun_prop)
  simp_rw [hF] at h
  have hh (n : ℕ) : (∫⁻ x, F n x ∂ν) ≤ ENNReal.ofReal (L^2)*realEnergy P f (t n) := by
    unfold F
    rw [←spectral _ (ht n)]
    unfold realEnergy phaseEnergy
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro z
    dsimp only
    rw [←ENNReal.ofReal_mul (sq_nonneg _),←mul_div_assoc (L^2)]
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (phase_diff _ _ _) (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (ht n).le))
  have hlim := ((ENNReal.continuous_const_mul (a := ENNReal.ofReal (L^2))
    ENNReal.ofReal_ne_top).continuousAt.tendsto.comp (realForm.comp ht0)).liminf_eq
  simp only [Function.comp_def] at hlim
  rw [←ENNReal.ofReal_mul (sq_nonneg _)] at hlim
  have H := h.trans ((liminf_le_liminf (Eventually.of_forall hh)).trans_eq hlim)
  have hi : Integrable (fun x => x) ν := ⟨by fun_prop,
    (hasFiniteIntegral_iff_ofReal supp).mpr (H.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hi supp,ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (sq_nonneg _) hη)] at H
  exact ⟨hi,H⟩

theorem energy_and_port (P : ℝ → Measure (Y × Y)) (f : Y → ℝ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {L η C X : ℝ} (hL : 0 < L) (hη : 0 ≤ η) (hC : 0 ≤ C)
    (rayleigh : η ≤ C*X) (supp : ∀ᵐ x ∂ν, 0 ≤ x)
    (realForm : Tendsto (realEnergy P f) (𝓝[>] 0) (𝓝 (ENNReal.ofReal η)))
    (spectral : ∀ s, 0 < s → phaseEnergy P f L s =
      ∫⁻ x, ENNReal.ofReal (heatDifference s x) ∂ν) :
    Integrable (fun x => x) ν ∧
    Tendsto (phaseEnergy P f L) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (∫ x,x ∂ν))) ∧
    (∫ x,x ∂ν) ≤ L^2*η ∧ (∫ x,x ∂ν) ≤ L^2*C*X ∧
    (0 < X → 1/((1+C)*X) ≤ (∫ x,1/(X+x/L^2) ∂ν) ∧
    (∫ x,1/(X+x/L^2) ∂ν) ≤ 1/X) := by
  obtain ⟨hi,hm⟩ := first_moment P f ν hη supp realForm spectral
  have hb := hm.trans (mul_le_mul_of_nonneg_left rayleigh (sq_nonneg L))
  rw [←mul_assoc] at hb
  refine ⟨hi,?_,hm,hb,fun hx => LocalLaws.inclusive_port ν hx hL hC supp hi hb⟩
  have hx (s : ℝ) (hs : 0 < s) :
      ∀ᵐ x ∂ν, 0 ≤ heatDifference s x ∧ ‖heatDifference s x‖ ≤ x := by
    filter_upwards [supp] with x hp
    have he : 0 ≤ heatDifference s x := div_nonneg
      (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))) hs.le
    refine ⟨he,?_⟩
    rw [Real.norm_of_nonneg he,heatDifference,div_le_iff₀ hs]
    linarith [Real.add_one_le_exp (-(s*x))]
  have ht : Tendsto (fun s => ∫ x,heatDifference s x ∂ν) (𝓝[>] 0) (𝓝 (∫ x,x ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => x) ?_ ?_ hi
      (.of_forall heatDifference_tendsto)
    · exact .of_forall fun s => by unfold heatDifference; fun_prop
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hx s hs).mono fun _ h => h.2
  apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [spectral s hs]
  exact ofReal_integral_eq_lintegral_ofReal (hi.mono' (by unfold heatDifference; fun_prop)
    ((hx s hs).mono fun _ h => h.2)) ((hx s hs).mono fun _ h => h.1)

end UV.Inclusive
