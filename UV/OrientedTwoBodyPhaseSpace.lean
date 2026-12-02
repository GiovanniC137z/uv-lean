import UV.TwoBodySpatialPhaseSpace

/-! Both physical energy orientations of the actual two-particle on-shell
measure. The selectors arise from the pushforward support and do not alter the
intrinsic positive one-particle energies. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
namespace UV

def orientedTwoBodyEnergyMeasure (m : ℝ) (P : TwoBodySpatialMomentum) (η : ℝ) : Measure ℝ :=
  (twoBodyEnergyMeasure m P).map (fun E => η * E)

def orientedTwoBodyPhaseDensity (m p η E : ℝ) : ℝ :=
  if 0 < η * E ∧ 4 * m ^ 2 < E ^ 2 - p ^ 2 then twoBodyBeta m (E ^ 2 - p ^ 2) / (8 * Real.pi)
  else 0

theorem orientedTwoBodyPhaseDensity_eq {η : ℝ} (hη : η ^ 2 = 1) (m p E : ℝ) :
    orientedTwoBodyPhaseDensity m p η E = twoBodyPhaseDensity m p (η * E) := by
  simp only [orientedTwoBodyPhaseDensity, twoBodyPhaseDensity, mul_pow, hη, one_mul]

theorem orientedTwoBodyEnergyMeasure_actual_pushforward (m : ℝ) (P : TwoBodySpatialMomentum) (η : ℝ) :
    orientedTwoBodyEnergyMeasure m P η = ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) •
      ((volume : Measure TwoBodySpatialMomentum).withDensity
        (fun q => ENNReal.ofReal (twoBodySpatialWeight m P q))).map
          (fun q => η * twoBodyOneParticleEnergy m q + η * twoBodyOneParticleEnergy m (P - q)) := by
  rw [orientedTwoBodyEnergyMeasure, twoBodyEnergyMeasure, Measure.map_smul,
    Measure.map_map (by fun_prop) (twoBodyTotalEnergy_continuous m P).measurable]
  congr 2
  funext q
  simp only [Function.comp_def, twoBodyTotalEnergy, mul_add]

theorem orientedTwoBodyEnergyMeasure_density {η : ℝ} (hη : η ^ 2 = 1)
    (m : ℝ) (P : TwoBodySpatialMomentum) :
    orientedTwoBodyEnergyMeasure m P η = volume.withDensity
      (fun E => ENNReal.ofReal (orientedTwoBodyPhaseDensity m ‖P‖ η E)) := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [orientedTwoBodyEnergyMeasure, lintegral_map hF (by fun_prop), twoBodyEnergyMeasure_density]
  have hfirst := lintegral_withDensity_eq_lintegral_mul volume
    (twoBodyPhaseDensity_measurable m ‖P‖).ennreal_ofReal
    (hF.comp (show Measurable (fun E : ℝ => η * E) by fun_prop))
  have hsecond := lintegral_withDensity_eq_lintegral_mul volume
    (show Measurable (fun E => ENNReal.ofReal (orientedTwoBodyPhaseDensity m ‖P‖ η E)) by
      simp_rw [orientedTwoBodyPhaseDensity_eq hη]
      exact ((twoBodyPhaseDensity_measurable m ‖P‖).comp (measurable_const.mul measurable_id)).ennreal_ofReal) hF
  simp only [Function.comp_def, Pi.mul_apply] at hfirst hsecond
  rw [hfirst, hsecond]
  simp_rw [orientedTwoBodyPhaseDensity_eq hη]
  rcases sq_eq_one_iff.mp hη with h | h
  · subst η
    simp only [one_mul]
  · subst η
    have hh := (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp_emb
      (Homeomorph.neg ℝ).measurableEmbedding
      (fun E => ENNReal.ofReal (twoBodyPhaseDensity m ‖P‖ E) * F (-E))
    simpa only [neg_neg, neg_one_mul] using hh.symm

theorem oriented_two_body_phase_space_density {η : ℝ} (hη : η ^ 2 = 1)
    {m E : ℝ} (P : TwoBodySpatialMomentum) (hE : 0 < η * E)
    (hs : 4 * m ^ 2 < E ^ 2 - ‖P‖ ^ 2) :
    orientedTwoBodyPhaseDensity m ‖P‖ η E =
      sqrt (1 - 4 * m ^ 2 / (E ^ 2 - ‖P‖ ^ 2)) / (8 * Real.pi) := by
  have hs' : 4 * m ^ 2 < (η * E) ^ 2 - ‖P‖ ^ 2 := by simpa only [mul_pow, hη, one_mul] using hs
  rw [orientedTwoBodyPhaseDensity_eq hη, twoBodyPhaseDensity, if_pos ⟨hE, hs'⟩]
  simp only [twoBodyBeta, mul_pow, hη, one_mul]

end UV
