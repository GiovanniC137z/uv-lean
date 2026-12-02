import UV.QEDPhaseSpaceSpectrum
import UV.QEDReferenceSpacelike

/-! Full real-axis and massless spectral specializations of the actual
unit-vertex current cut. The massive analytic subtraction and the massless
physical cut are kept as their respective well-defined constructions. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace UV

theorem qed_current_rest_frame_spectrum (e m s : ℝ) :
    qedReferencePhaseSpectrum e m 0 (Real.sqrt s) =
      if 4*m^2<s then e^2/(12*Real.pi)*(1+2*m^2/s)*Real.sqrt (1-4*m^2/s) else 0 := by
  by_cases hs : 0 ≤ s
  · by_cases h : 4*m^2<s
    · have hp : 0<s := lt_of_le_of_lt (by positivity) h
      simp [qedReferencePhaseSpectrum, Real.sq_sqrt hs, Real.sqrt_pos.mpr hp, h, twoBodyBeta]
    · simp [qedReferencePhaseSpectrum, Real.sq_sqrt hs, h]
  · have hnon : s ≤ 0 := le_of_not_ge hs
    have hn : ¬4*m^2<s := by nlinarith [sq_nonneg m]
    simp [qedReferencePhaseSpectrum, Real.sqrt_eq_zero_of_nonpos hnon, hn]

theorem qed_massless_current_spectrum (e p E : ℝ) :
    qedReferencePhaseSpectrum e 0 p E =
      if 0<E ∧ 0<E^2-p^2 then e^2/(12*Real.pi) else 0 := by
  simp [qedReferencePhaseSpectrum, twoBodyBeta]

theorem qed_massless_current_rest_frame (e s : ℝ) :
    qedReferencePhaseSpectrum e 0 0 (Real.sqrt s) =
      if 0<s then e^2/(12*Real.pi) else 0 := by
  rw [qed_current_rest_frame_spectrum]
  simp

theorem qed_current_matches_full_analytic_spectrum {m : ℝ} (hm : 0<m) (e s : ℝ) :
    qedReferencePhaseSpectrum e m 0 (Real.sqrt s) =
      (qedReferenceUpperBoundary e m s).im := by
  rw [qed_current_rest_frame_spectrum, qed_reference_spectrum_all_real hm]

/-- Integrability is transported back to the actual massive or massless
two-particle momentum measure; the tested cut is an ordinary finite integral. -/
theorem qed_actual_current_test_integrable (e m p : ℝ) {φ : ℝ → ℝ}
    (hmφ : Measurable φ) (hφ : Integrable φ) :
    Integrable (fun q : TwoBodyAxialMomentum =>
      φ (twoBodyAxialTotalEnergy m p q)*qedAxialCurrentCoefficient e m p (twoBodyAxialTotalEnergy m p q))
      (volume.withDensity (fun q => ENNReal.ofReal (twoBodyAxialWeight m p q))) := by
  have hi := qed_axial_current_energy_integrable e m p hφ
  rw [twoBodyAxialEnergyMeasure,
    integrable_smul_measure
      (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity : 0<((2*Real.pi)^2)⁻¹)))
      ENNReal.ofReal_ne_top] at hi
  exact (integrable_map_measure
    (hmφ.mul (qed_current_coefficient_measurable e m p)).aestronglyMeasurable
    (twoBodyAxialTotalEnergy_continuous m p).measurable.aemeasurable).mp hi

end UV
