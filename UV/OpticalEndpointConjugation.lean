import UV.OpticalEndpointPrepared

/-! Relate the bounded Markov iteration to the actual half-density semigroup, retaining the free ground energy. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open ProbabilityTheory
open private UV.OpticalPairVolume.heat_kernel_integrable_mul
  UV.OpticalPairVolume.density_row UV.OpticalPairVolume.measurable_density_row
  UV.OpticalPairVolume.transition_density_ae from UV.NeutralTipGroundKernel
variable {t : ℝ}

def evolve (t : ℝ) (F : Test) (r : ℝ) := ∫ s,F.f s ∂neutralGroundKernel t r

theorem test_integrable (F : Test) (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable F.f μ := by
  obtain ⟨C,h⟩ := F.bound
  apply Integrable.of_bound F.m.aestronglyMeasurable C
  exact ae_of_all _ fun x => (Real.norm_of_nonneg (F.nn x)).trans_le (h x)

theorem evolve_meas (t : ℝ) (F : Test) : Measurable (evolve t F) := by
  have a : evolve t F=fun r =>
      (∫⁻ s,ENNReal.ofReal (F.f s) ∂neutralGroundKernel t r).toReal := by
    funext r
    exact integral_eq_lintegral_of_nonneg_ae (.of_forall F.nn) F.m.aestronglyMeasurable
  rw [a]
  exact F.m.ennreal_ofReal.lintegral_kernel.ennreal_toReal

theorem evolve_pos (t : ℝ) (F : Test) (r : ℝ) : 0≤evolve t F r := integral_nonneg F.nn
theorem evolve_bound (ht : 0<t) (F : Test) {C : ℝ} (b : ∀ r,F.f r≤C) (r : ℝ) :
    evolve t F r ≤ C := by
  letI := neutral_ground_kernel_markov ht
  letI := (neutral_ground_kernel_markov ht).isProbabilityMeasure r
  exact (integral_mono (test_integrable F (neutralGroundKernel t r)) (integrable_const C) b).trans_eq
    (by simp)

theorem heat_read (ht : 0<t) (F : Test) :
    ∀ᵐ r ∂radialMeasure,
      (neutralFriedrichsHeat t (vec F) r).re =
        ∫ s,(neutralFriedrichsKernel t r s).re*(unitWave s*F.f s) ∂radialMeasure := by
  filter_upwards [neutral_friedrichs_kernel_action ht (vec F)] with r hr
  rw [hr,←RCLike.re_eq_complex_re,
    ←integral_re (UV.OpticalPairVolume.heat_kernel_integrable_mul t r (vec F))]
  apply integral_congr_ae
  filter_upwards [vec_coe F] with s hv
  rw [hv,wave,RCLike.re_eq_complex_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem heat_conjugate (ht : 0<t) (F : Test) :
    ∀ᵐ r ∂radialMeasure,unitWave r*evolve t F r =
      exp (t*energy)*(neutralFriedrichsHeat t (vec F) r).re := by
  filter_upwards [radial_in,heat_read ht F] with r hr h
  rw [h,evolve,UV.OpticalPairVolume.density_row t hr,
    integral_withDensity_eq_integral_toReal_smul (UV.OpticalPairVolume.measurable_density_row t r)
      ((UV.OpticalPairVolume.transition_density_ae t hr).mono fun s hs=>hs ▸ ENNReal.ofReal_lt_top) _,
    ←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [UV.OpticalPairVolume.transition_density_ae t hr,radial_in] with s hw hs
  rw [hw,ENNReal.toReal_ofReal (neutral_ground_transition_nonnegative ht hr hs),smul_eq_mul,
    wave_read hr,wave_read hs]
  have p : 0<mode r := neutral_first_regular_mode.2.2.2.1 r hr
  change (mode r/baseScale)*(exp (t*energy)*(neutralFriedrichsKernel t r s).re*
    mode s/mode r*F.f s)=exp (t*energy)*((neutralFriedrichsKernel t r s).re*(mode s/baseScale*F.f s))
  by_cases e : baseScale=0
  · simp [e]
  field_simp

end UV.OpticalMoment
