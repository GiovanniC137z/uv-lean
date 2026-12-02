import UV.QEDOnShellCurrent
import UV.QEDReferenceBoundary
import UV.TwoBodyAxialPhaseSpace

/-! The independently normalized unit-vertex current cut. Its scalar
projection is the actual Clifford trace integrated against the actual
two-particle measure. The resulting density agrees with the independently
computed logarithmic boundary. -/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace UV

def qedAxialCurrentCoefficient (e m p E : ℝ) : ℝ :=
  (-e^2/(6*(E^2-p^2)))*(-4*(E^2-p^2+2*m^2))

def qedReferencePhaseSpectrum (e m p E : ℝ) : ℝ :=
  if 0<E ∧ 4*m^2<E^2-p^2 then
    e^2/(12*Real.pi)*(1+2*m^2/(E^2-p^2))*twoBodyBeta m (E^2-p^2) else 0

def qedAxialCurrentFunctional (e m p : ℝ) (φ : ℝ → ℝ) : ℝ :=
  ((2*Real.pi)^2)⁻¹ * ∫ q : TwoBodyAxialMomentum,
    φ (twoBodyAxialTotalEnergy m p q)*
      ((-e^2/(6*((twoBodyAxialTotalEnergy m p q)^2-p^2)))*
        (∑ μ : Fin 4, lorentzMetricDiagonal μ*unitVertexCurrentTensor m
          (qedAxialPositiveParticle m q) (qedAxialNegativeParticle m p q) μ μ).re)
    ∂(volume.withDensity (fun q => ENNReal.ofReal (twoBodyAxialWeight m p q)))

theorem qed_axial_current_factor (e m p : ℝ) (q : TwoBodyAxialMomentum) :
    (-e^2/(6*((twoBodyAxialTotalEnergy m p q)^2-p^2)))*
      (∑ μ : Fin 4, lorentzMetricDiagonal μ*unitVertexCurrentTensor m
        (qedAxialPositiveParticle m q) (qedAxialNegativeParticle m p q) μ μ).re =
      qedAxialCurrentCoefficient e m p (twoBodyAxialTotalEnergy m p q) := by
  rw [qed_axial_current_trace, Complex.ofReal_re]
  rfl

theorem qed_current_coefficient_measurable (e m p : ℝ) :
    Measurable (qedAxialCurrentCoefficient e m p) := by
  unfold qedAxialCurrentCoefficient
  fun_prop

theorem qed_reference_phase_spectrum_measurable (e m p : ℝ) :
    Measurable (qedReferencePhaseSpectrum e m p) := by
  unfold qedReferencePhaseSpectrum twoBodyBeta
  apply Measurable.ite
  · exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_const
        (by fun_prop : Measurable (fun E : ℝ => E^2-p^2)))
  · fun_prop
  · exact measurable_const

theorem twoBodyPhaseDensity_nonneg (m p E : ℝ) : 0 ≤ twoBodyPhaseDensity m p E := by
  unfold twoBodyPhaseDensity twoBodyBeta
  split_ifs <;> positivity

theorem qed_current_phase_density (e m p E : ℝ) :
    twoBodyPhaseDensity m p E*qedAxialCurrentCoefficient e m p E =
      qedReferencePhaseSpectrum e m p E := by
  by_cases h : 0<E ∧ 4*m^2<E^2-p^2
  · have hs : E^2-p^2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (by positivity) h.2)
    simp only [twoBodyPhaseDensity, qedReferencePhaseSpectrum, if_pos h, qedAxialCurrentCoefficient]
    field_simp [hs]
    ring
  · simp [twoBodyPhaseDensity, qedReferencePhaseSpectrum, h]

theorem qed_reference_phase_spectrum_bounds (e m p E : ℝ) :
    0 ≤ qedReferencePhaseSpectrum e m p E ∧
      qedReferencePhaseSpectrum e m p E ≤ e^2/(8*Real.pi) := by
  by_cases h : 0<E ∧ 4*m^2<E^2-p^2
  · have hs : 0<E^2-p^2 := lt_of_le_of_lt (by positivity) h.2
    have hx : 0 ≤ m^2/(E^2-p^2) := div_nonneg (sq_nonneg _) hs.le
    have hx' : m^2/(E^2-p^2) ≤ 1/4 := by
      apply (div_le_iff₀ hs).mpr
      linarith [h.2]
    have hb0 : 0 ≤ twoBodyBeta m (E^2-p^2) := Real.sqrt_nonneg _
    have hb1 : twoBodyBeta m (E^2-p^2) ≤ 1 := by
      unfold twoBodyBeta
      apply (Real.sqrt_le_iff).mpr
      constructor
      · norm_num
      · have hd : 0 ≤ 4*m^2/(E^2-p^2) := by positivity
        nlinarith
    have hc : 0 ≤ e^2/(12*Real.pi) := by positivity
    have hf : 0 ≤ 1+2*m^2/(E^2-p^2) := by positivity
    have hf' : 1+2*m^2/(E^2-p^2) ≤ 3/2 := by
      have he : 2*m^2/(E^2-p^2)=2*(m^2/(E^2-p^2)) := by ring
      rw [he]
      linarith
    simp only [qedReferencePhaseSpectrum, if_pos h]
    constructor
    · exact mul_nonneg (mul_nonneg hc hf) hb0
    · calc
        _ ≤ e^2/(12*Real.pi)*(3/2) := by
          exact (mul_le_of_le_one_right (mul_nonneg hc hf) hb1).trans
            (mul_le_mul_of_nonneg_left hf' hc)
        _ = _ := by ring
  · simp only [qedReferencePhaseSpectrum, if_neg h]
    exact ⟨le_rfl,by positivity⟩

theorem qed_reference_test_spectrum_integrable (e m p : ℝ) {φ : ℝ → ℝ}
    (hφ : Integrable φ) : Integrable (fun E => φ E*qedReferencePhaseSpectrum e m p E) := by
  apply (hφ.norm.const_mul (e^2/(8*Real.pi))).mono'
    (hφ.aestronglyMeasurable.mul (qed_reference_phase_spectrum_measurable e m p).aestronglyMeasurable)
  filter_upwards with E
  change ‖φ E*qedReferencePhaseSpectrum e m p E‖ ≤ e^2/(8*Real.pi)*‖φ E‖
  rw [norm_mul, Real.norm_of_nonneg (qed_reference_phase_spectrum_bounds e m p E).1]
  exact (mul_le_mul_of_nonneg_left (qed_reference_phase_spectrum_bounds e m p E).2
    (norm_nonneg _)).trans_eq (mul_comm _ _)

theorem qed_axial_current_energy_integrable (e m p : ℝ) {φ : ℝ → ℝ}
    (hφ : Integrable φ) :
    Integrable (fun E => φ E*qedAxialCurrentCoefficient e m p E) (twoBodyAxialEnergyMeasure m p) := by
  rw [twoBodyAxialEnergyMeasure_density,
    integrable_withDensity_iff_integrable_smul'
      (twoBodyPhaseDensity_measurable m p).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he (E : ℝ) :
      (ENNReal.ofReal (twoBodyPhaseDensity m p E)).toReal •
        (φ E*qedAxialCurrentCoefficient e m p E) =
      φ E*qedReferencePhaseSpectrum e m p E := by
    rw [ENNReal.toReal_ofReal (twoBodyPhaseDensity_nonneg m p E), smul_eq_mul,
      ← qed_current_phase_density e m p E]
    ring
  simpa only [he] using qed_reference_test_spectrum_integrable e m p hφ

/-- A tested equality for the actual spin trace and actual normalized
on-shell measure, not merely an algebraic candidate for a density. -/
theorem qed_axial_current_tested_spectrum (e m p : ℝ) (φ : ℝ → ℝ) (hφ : Measurable φ) :
    qedAxialCurrentFunctional e m p φ =
      ∫ E : ℝ, φ E*qedReferencePhaseSpectrum e m p E := by
  have hg : Measurable (fun E => φ E*qedAxialCurrentCoefficient e m p E) :=
    hφ.mul (qed_current_coefficient_measurable e m p)
  have hmap : (∫ E : ℝ, φ E*qedAxialCurrentCoefficient e m p E ∂twoBodyAxialEnergyMeasure m p) =
      qedAxialCurrentFunctional e m p φ := by
    rw [twoBodyAxialEnergyMeasure, integral_smul_measure,
      integral_map_of_stronglyMeasurable (twoBodyAxialTotalEnergy_continuous m p).measurable
        hg.stronglyMeasurable]
    simp only [ENNReal.toReal_ofReal (by positivity : 0 ≤ ((2*Real.pi)^2)⁻¹), smul_eq_mul]
    unfold qedAxialCurrentFunctional
    simp_rw [qed_axial_current_factor]
  rw [← hmap, twoBodyAxialEnergyMeasure_density,
    integral_withDensity_eq_integral_toReal_smul
      (twoBodyPhaseDensity_measurable m p).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with E
  rw [ENNReal.toReal_ofReal (twoBodyPhaseDensity_nonneg m p E), smul_eq_mul,
    ← qed_current_phase_density e m p E]
  ring

theorem qed_reference_phase_matches_analytic_boundary {m E : ℝ} (hm : 0<m) (hE : 0<E)
    (e p : ℝ) (hs : 0 ≤ E^2-p^2) :
    qedReferencePhaseSpectrum e m p E = (qedReferenceUpperBoundary e m (E^2-p^2)).im := by
  rw [qed_reference_spectrum_with_threshold hm hs]
  simp only [qedReferencePhaseSpectrum, hE, true_and, twoBodyBeta]

end UV
