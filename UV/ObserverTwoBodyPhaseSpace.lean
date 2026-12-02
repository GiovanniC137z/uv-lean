import UV.LorentzOrientation
import UV.OrientedTwoBodyPhaseSpace

/-! The invariant future-observer selector in the manuscript's actual
two-body phase-space formula, including arbitrary spatial momentum and both
energy orientations. -/
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace UV

def twoBodyFourMomentum (E : ℝ) (P : TwoBodySpatialMomentum) : Fin 4 → ℝ :=
  ![E,P 0,P 1,P 2]

theorem twoBodyFourMomentum_invariant (E : ℝ) (P : TwoBodySpatialMomentum) :
    feynmanLorentzSquare (twoBodyFourMomentum E P)=E^2-‖P‖^2 := by
  have hn : ‖P‖^2=(P 0)^2+(P 1)^2+(P 2)^2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
    ring
  change E^2-(P 0)^2-(P 1)^2-(P 2)^2=E^2-‖P‖^2
  rw [hn]
  ring

def observerTwoBodyPhaseDensity (m : ℝ) (e : Fin 4 → ℝ)
    (P : TwoBodySpatialMomentum) (η E : ℝ) : ℝ :=
  if 0<η*lorentzPairing e (twoBodyFourMomentum E P) ∧ 4*m^2<E^2-‖P‖^2 then
    twoBodyBeta m (E^2-‖P‖^2)/(8*Real.pi) else 0

theorem observer_two_body_phase_density_eq {e : Fin 4 → ℝ}
    (he : 0<feynmanLorentzSquare e) (he0 : 0<e 0) {η : ℝ} (hη : η^2=1)
    (m : ℝ) (P : TwoBodySpatialMomentum) (E : ℝ) :
    observerTwoBodyPhaseDensity m e P η E=orientedTwoBodyPhaseDensity m ‖P‖ η E := by
  by_cases hs : 4*m^2<E^2-‖P‖^2
  · have ht : 0<feynmanLorentzSquare (twoBodyFourMomentum E P) := by
      rw [twoBodyFourMomentum_invariant]
      exact lt_of_le_of_lt (by positivity) hs
    have hsel : 0<η*lorentzPairing e (twoBodyFourMomentum E P) ↔ 0<η*E :=
      lorentz_observer_oriented_selector he he0 ht hη
    simp only [observerTwoBodyPhaseDensity, orientedTwoBodyPhaseDensity, hsel]
  · simp [observerTwoBodyPhaseDensity, orientedTwoBodyPhaseDensity, hs]

theorem observer_two_body_phase_space_measure {e : Fin 4 → ℝ}
    (he : 0<feynmanLorentzSquare e) (he0 : 0<e 0) {η : ℝ} (hη : η^2=1)
    (m : ℝ) (P : TwoBodySpatialMomentum) :
    orientedTwoBodyEnergyMeasure m P η = volume.withDensity
      (fun E => ENNReal.ofReal (observerTwoBodyPhaseDensity m e P η E)) := by
  simp_rw [observer_two_body_phase_density_eq he he0 hη]
  exact orientedTwoBodyEnergyMeasure_density hη m P

end UV
