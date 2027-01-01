import UV.TwoBodyAxialPhaseSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Pi

/-! The pushforward by the sum of the two positive shell roots for arbitrary spatial
total momentum. The axial computation is transported by a volume-preserving
orthogonal map, so no Lorentz covariance is assumed. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
namespace UV

abbrev TwoBodySpatialMomentum := EuclideanSpace ℝ (Fin 3)

def twoBodyOneParticleEnergy (m : ℝ) (q : TwoBodySpatialMomentum) : ℝ :=
  sqrt (‖q‖ ^ 2 + m ^ 2)

def twoBodyTotalEnergy (m : ℝ) (P q : TwoBodySpatialMomentum) : ℝ :=
  twoBodyOneParticleEnergy m q + twoBodyOneParticleEnergy m (P - q)

def twoBodySpatialWeight (m : ℝ) (P q : TwoBodySpatialMomentum) : ℝ :=
  1 / (4 * twoBodyOneParticleEnergy m q * twoBodyOneParticleEnergy m (P - q))

/-- The spatial momentum delta has set q2=P-q1. Both on-shell geo-momentum
magnitudes and all state/Fourier factors remain in this actual pushforward. -/
def twoBodyEnergyMeasure (m : ℝ) (P : TwoBodySpatialMomentum) : Measure ℝ :=
  ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) •
    ((volume : Measure TwoBodySpatialMomentum).withDensity
      (fun q => ENNReal.ofReal (twoBodySpatialWeight m P q))).map (twoBodyTotalEnergy m P)

theorem twoBodyTotalEnergy_continuous (m : ℝ) (P : TwoBodySpatialMomentum) :
    Continuous (twoBodyTotalEnergy m P) := by
  unfold twoBodyTotalEnergy twoBodyOneParticleEnergy
  fun_prop

theorem twoBodySpatialWeight_measurable (m : ℝ) (P : TwoBodySpatialMomentum) :
    Measurable (twoBodySpatialWeight m P) := by
  unfold twoBodySpatialWeight twoBodyOneParticleEnergy
  fun_prop

theorem twoBodyEnergyMeasure_lintegral (m : ℝ) (P : TwoBodySpatialMomentum)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ E, F E ∂twoBodyEnergyMeasure m P) = ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) *
      ∫⁻ q : TwoBodySpatialMomentum, ENNReal.ofReal (twoBodySpatialWeight m P q) * F (twoBodyTotalEnergy m P q) := by
  rw [twoBodyEnergyMeasure, lintegral_smul_measure,
    lintegral_map hF (twoBodyTotalEnergy_continuous m P).measurable]
  simp only [smul_eq_mul]
  have hw := lintegral_withDensity_eq_lintegral_mul volume
    (twoBodySpatialWeight_measurable m P).ennreal_ofReal
    (hF.comp (twoBodyTotalEnergy_continuous m P).measurable)
  simp only [Function.comp_def, Pi.mul_apply] at hw
  rw [hw]

theorem twoBodyEnergyMeasure_orthogonal (m : ℝ)
    (U : TwoBodySpatialMomentum ≃ₗᵢ[ℝ] TwoBodySpatialMomentum) (P : TwoBodySpatialMomentum) :
    twoBodyEnergyMeasure m (U P) = twoBodyEnergyMeasure m P := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [twoBodyEnergyMeasure_lintegral m (U P) F hF, twoBodyEnergyMeasure_lintegral m P F hF]
  congr 1
  have h := U.measurePreserving.lintegral_comp_emb U.toHomeomorph.measurableEmbedding
    (fun q => ENNReal.ofReal (twoBodySpatialWeight m (U P) q) * F (twoBodyTotalEnergy m (U P) q))
  simpa only [twoBodySpatialWeight, twoBodyTotalEnergy, twoBodyOneParticleEnergy,
    ← map_sub, U.norm_map] using h.symm

def twoBodyAxialCoordinates : TwoBodySpatialMomentum ≃ᵐ TwoBodyAxialMomentum :=
  (EuclideanSpace.measurableEquiv (Fin 3)).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (EuclideanSpace.measurableEquiv (Fin 2)).symm))

theorem twoBodyAxialCoordinates_preserving : MeasurePreserving twoBodyAxialCoordinates := by
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)).symm).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
        (EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)))

theorem twoBodyAxialCoordinates_apply (q : TwoBodySpatialMomentum) :
    twoBodyAxialCoordinates q = (q 0, WithLp.toLp 2 (fun i : Fin 2 => q i.succ)) := by
  rfl

def twoBodyAxis (p : ℝ) : TwoBodySpatialMomentum := EuclideanSpace.single 0 p

theorem twoBodyAxialCoordinates_norm_sq (q : TwoBodySpatialMomentum) :
    ‖q‖ ^ 2 = (twoBodyAxialCoordinates q).1 ^ 2 + ‖(twoBodyAxialCoordinates q).2‖ ^ 2 := by
  rw [twoBodyAxialCoordinates_apply]
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs,
    PiLp.toLp_apply]

theorem twoBodyAxialCoordinates_axis_sub_norm_sq (p : ℝ) (q : TwoBodySpatialMomentum) :
    ‖twoBodyAxis p - q‖ ^ 2 =
      (p - (twoBodyAxialCoordinates q).1) ^ 2 + ‖(twoBodyAxialCoordinates q).2‖ ^ 2 := by
  rw [twoBodyAxialCoordinates_apply]
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, twoBodyAxis, Real.norm_eq_abs, sq_abs]

theorem twoBodyEnergyMeasure_axis (m p : ℝ) :
    twoBodyEnergyMeasure m (twoBodyAxis p) = twoBodyAxialEnergyMeasure m p := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [twoBodyEnergyMeasure_lintegral m (twoBodyAxis p) F hF,
    twoBodyAxialEnergyMeasure, lintegral_smul_measure,
    lintegral_map hF (twoBodyAxialTotalEnergy_continuous m p).measurable]
  simp only [smul_eq_mul]
  have hw := lintegral_withDensity_eq_lintegral_mul volume
    (twoBodyAxialWeight_measurable m p).ennreal_ofReal
    (hF.comp (twoBodyAxialTotalEnergy_continuous m p).measurable)
  simp only [Function.comp_def, Pi.mul_apply] at hw
  rw [hw]
  congr 1
  rw [← twoBodyAxialCoordinates_preserving.lintegral_comp_emb twoBodyAxialCoordinates.measurableEmbedding]
  apply lintegral_congr
  intro q
  unfold twoBodySpatialWeight twoBodyTotalEnergy twoBodyOneParticleEnergy
    twoBodyAxialWeight twoBodyAxialTotalEnergy twoBodyAxialEnergy
  rw [twoBodyAxialCoordinates_norm_sq q, twoBodyAxialCoordinates_axis_sub_norm_sq p q]

theorem twoBodyEnergyMeasure_density (m : ℝ) (P : TwoBodySpatialMomentum) :
    twoBodyEnergyMeasure m P = volume.withDensity
      (fun E => ENNReal.ofReal (twoBodyPhaseDensity m ‖P‖ E)) := by
  let U := (ℝ ∙ (P - twoBodyAxis ‖P‖))ᗮ.reflection
  have hU : U P = twoBodyAxis ‖P‖ := by
    apply Submodule.reflection_sub
    simp only [twoBodyAxis, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg P)]
  rw [← twoBodyEnergyMeasure_orthogonal m U P, hU, twoBodyEnergyMeasure_axis,
    twoBodyAxialEnergyMeasure_density]

theorem two_body_phase_space_density {m E : ℝ} (P : TwoBodySpatialMomentum)
    (hE : 0 < E) (hs : 4 * m ^ 2 < E ^ 2 - ‖P‖ ^ 2) :
    twoBodyPhaseDensity m ‖P‖ E =
      sqrt (1 - 4 * m ^ 2 / (E ^ 2 - ‖P‖ ^ 2)) / (8 * Real.pi) := by
  rw [twoBodyPhaseDensity, if_pos ⟨hE, hs⟩]
  rfl

end UV
