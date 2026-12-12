import UV.RevisionGaussExchange
import UV.ResumeSpectrumBulk
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The even-frequency spectral average and its sharp positive-ray bound.
The oriented coefficient in RevisionGaussExchange is kept separate. -/
noncomputable section
open Complex MeasureTheory Set
open scoped ComplexConjugate
namespace UV.RevisionGaussExchange

theorem opposite_frequency (μ : Measure ℝ) (u : ℝ) :
    chargeResolvent μ (-u) = conj (chargeResolvent μ u) := by
  simp [chargeResolvent, ← integral_conj, mul_neg]

theorem symmetric_frequency (μ : Measure ℝ) [IsFiniteMeasure μ] {u : ℝ} (hu : 0 < u) :
    (chargeResolvent μ u + chargeResolvent μ (-u)) / 2 =
      ((∫ E, E / (u^2 + E^2) ∂μ : ℝ) : ℂ) := by
  rw [opposite_frequency, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)]
  congr 1
  unfold chargeResolvent
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (charge_resolvent_integrable μ hu)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun E => ?_)
  simp [Complex.inv_re, Complex.normSq_apply, sq, add_comm]

private theorem ray_integral (E : ℝ) :
    IntegrableOn (fun u : ℝ => E / (u^2 + E^2)) (Ioi 0) ∧
      (∫ u in Ioi (0:ℝ), ‖E / (u^2 + E^2)‖) ≤ Real.pi / 2 := by
  by_cases h : E = 0
  · simp [h]; positivity
  have hp := abs_pos.mpr h
  constructor
  · simpa only [div_eq_mul_inv, sq_abs] using
      (RevisionSpectrum.resumeCauchy_integrable |E| hp).const_mul E
  · have he (u : ℝ) : ‖E / (u^2 + E^2)‖ = |E| * (u^2 + |E|^2)⁻¹ := by
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ u^2+E^2),
        sq_abs, div_eq_mul_inv]
    simp_rw [he]
    rw [integral_const_mul, RevisionSpectrum.resumeCauchy_integral _ hp]
    exact le_of_eq (by field_simp)

def evenKernel (p : ℝ × ℝ) : ℝ := p.1 / (p.2^2 + p.1^2)

theorem symmetric_bound (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IntegrableOn (fun u => (chargeResolvent μ u + chargeResolvent μ (-u)) / 2) (Ioi 0) ∧
    (∫ u in Ioi (0 : ℝ), ‖(chargeResolvent μ u + chargeResolvent μ (-u)) / 2‖)
      ≤ Real.pi / 2 * (μ univ).toReal := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  have hmeas : Measurable evenKernel := by unfold evenKernel; fun_prop
  have hi : Integrable evenKernel (μ.prod ν) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr ⟨
      Filter.Eventually.of_forall (fun E => (ray_integral E).1), ?_⟩
    refine (integrable_const (Real.pi / 2)).mono'
      hmeas.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with E
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (ray_integral E).2
  have he : (fun u => (chargeResolvent μ u + chargeResolvent μ (-u)) / 2) =ᵐ[ν]
      fun u => ((∫ E, evenKernel (E,u) ∂μ : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with u hu
    exact symmetric_frequency μ hu
  refine ⟨hi.integral_prod_right.ofReal.congr he.symm, ?_⟩
  have hh : (fun u => ‖(chargeResolvent μ u + chargeResolvent μ (-u)) / 2‖) =ᵐ[ν]
      fun u => ‖((∫ E, evenKernel (E,u) ∂μ : ℝ) : ℂ)‖ := he.mono fun _ h => congrArg norm h
  rw [integral_congr_ae hh]
  simp only [Complex.norm_real]
  calc
    _ ≤ ∫ u, ∫ E, ‖evenKernel (E,u)‖ ∂μ ∂ν :=
      integral_mono hi.integral_prod_right.norm hi.norm.integral_prod_right
        (fun _ => norm_integral_le_integral_norm _)
    _ = ∫ E, ∫ u, ‖evenKernel (E,u)‖ ∂ν ∂μ := by
      rw [← integral_prod_symm _ hi.norm, integral_prod _ hi.norm]
    _ ≤ ∫ _E, Real.pi / 2 ∂μ :=
      integral_mono hi.norm.integral_prod_left (integrable_const _) (fun E => (ray_integral E).2)
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]; rfl

/-- The scalar spectral measure is allowed to vary with the marked frequency.
Only energies in the actual interval [-u,u] enter this lower estimate. -/
theorem window_lower (μ : Measure ℝ) [IsFiniteMeasure μ] {u : ℝ} (hu : 0 < u) :
    (μ (Icc (-u) u)).toReal / u ≤ 2 * ‖chargeResolvent μ u‖ := by
  let f (E : ℝ) := u^2 / (u^2 + E^2)
  have hi : Integrable f μ := by
    refine (integrable_const 1).mono' (by unfold f; exact (by fun_prop : Measurable
      (fun E : ℝ => u^2 / (u^2 + E^2))).aestronglyMeasurable) ?_
    filter_upwards with E
    unfold f
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (by linarith [sq_nonneg E])
  have step : (∫ _E in Icc (-u) u, (1/2 : ℝ) ∂μ) ≤ ∫ E, f E ∂μ := by
    refine (setIntegral_mono_on (integrableOn_const (C := 1/2) (measure_ne_top μ _))
      hi.integrableOn measurableSet_Icc ?_).trans (integral_mono_measure
        Measure.restrict_le_self (Filter.Eventually.of_forall fun E => by unfold f; positivity) hi)
    intro E hE
    unfold f
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_le_sq' hE.1 hE.2]
  unfold f at step
  rw [setIntegral_const, smul_eq_mul, ← charge_resolvent_im μ hu] at step
  have h := (neg_le_abs _).trans (Complex.abs_im_le_norm (chargeResolvent μ u))
  rw [div_le_iff₀ hu]
  unfold Measure.real at step
  nlinarith [mul_le_mul_of_nonneg_left h hu.le]

/-- Necessary joint Gauss-window condition for the oriented exchange.
Here μ(p,u) is the spectral measure evaluated at the reached vector.
The estimate needs no frequency-independent vertex or first moment. -/
theorem gauss_window {P : Type*} [MeasurableSpace P] (ν : Measure P)
    (μ : P → ℝ → Measure ℝ) (c : P → ℝ)
    (hc : ∀ p, 0 ≤ c p) (hfin : ∀ p u, 1 < u → IsFiniteMeasure (μ p u))
    (hint : Integrable (fun x : P × ℝ => (c x.1 : ℂ) * chargeResolvent (μ x.1 x.2) x.2)
        (ν.prod volume)) :
    (∫⁻ p, ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal
        (c p * ((μ p u) (Icc (-u) u)).toReal / u) ∂volume ∂ν) < ⊤ := by
  have hi := hint.norm.const_mul (2 : ℝ)
  have h := (hasFiniteIntegral_iff_norm _).mp hi.hasFiniteIntegral
  rw [lintegral_prod _ hi.norm.aemeasurable.ennreal_ofReal] at h
  refine lt_of_le_of_lt (lintegral_mono fun p => ?_) h
  refine le_trans ?_ (lintegral_mono_set (subset_univ (Ioi (1:ℝ))) |>.trans
    (by rw [Measure.restrict_univ]))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  letI := hfin p u hu
  apply ENNReal.ofReal_le_ofReal
  dsimp only
  refine le_trans ?_ (Real.le_norm_self _)
  rw [mul_div_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc p)]
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (window_lower (μ p u) (lt_trans zero_lt_one hu)) (hc p)

end UV.RevisionGaussExchange

namespace UV.SpectralLapse
open Real

/-- Dimensionless form of the free vector coefficient at positive lapse. -/
theorem vector_rescale {m z : ℝ} (hm : 0 < m) (hz : 0 < z) (τ : ℝ) :
    let x := z / m^2
    let a := m^2 * τ
    z * (Real.exp (-τ*z) / (m^2 + z * Real.exp (-2*τ*z))) =
    x * Real.exp (-a*x) / (1+x*Real.exp (-2*a*x)) := by
  dsimp
  rw [show -(m^2*τ)*(z/m^2) = -τ*z by field_simp,
      show -2*(m^2*τ)*(z/m^2) = -2*τ*z by field_simp]
  field_simp

theorem vector_cosh (a : ℝ) {x : ℝ} (hx : 0 < x) :
    x * Real.exp (-a*x) / (1+x*Real.exp (-2*a*x)) =
      Real.sqrt x / (2 * Real.cosh (a*x - 1/2 * Real.log x)) := by
  rw [Real.cosh_eq, show 1/2 * Real.log x = Real.log x / 2 by ring, Real.exp_neg,
    Real.exp_sub, Real.exp_half, Real.exp_log hx, neg_mul, Real.exp_neg,
    show -2*a*x = -(a*x+a*x) by ring, Real.exp_neg, Real.exp_add]
  have h := Real.sqrt_pos.mpr hx
  field_simp
  nlinarith [Real.sq_sqrt hx.le]

end UV.SpectralLapse
