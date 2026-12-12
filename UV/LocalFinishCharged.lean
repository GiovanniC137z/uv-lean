import UV.LocalFinishHeat
import UV.ContinueFiveBallPortalAction
/-! The transverse trace in the winding calculation comes from the
Dirac vertices. Dividing by the external port weights removes both
unit-mass mediator legs without modifying the charged loop. -/
noncomputable section
namespace UV.LocalLaws
open MeasureTheory Set Real UV.SectorPlane
open scoped ENNReal RealInnerProductSpace

theorem charged_trace {t : ℝ} (ht : 0<t) (Q : ScalarMomentum) (hq : Q≠0)
    (u : UnitVector ScalarMomentum) (hQ : ⟪u.val,Q⟫=0) :
    t * portalActionHeat 0 1 t Q u / (portalEuclidean 1 (‖Q‖^2))^2 =
      heatTrace t (‖Q‖^2) / ‖Q‖^2 := by
  rw [portal_action_proper_time 0 1 ht Q hq u hQ,current_trace ht]
  have h0 : 0<‖Q‖ := norm_pos_iff.mpr hq
  unfold portalBare portalEuclidean portalMark arc
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,exp_zero,
    mul_one,neg_mul]
  field_simp

theorem wound_from_vertices (m L w : ℝ) (hl : 0<L)
    (Q : ScalarMomentum) (hq : Q≠0) (u : UnitVector ScalarMomentum) (hQ : ⟪u.val,Q⟫=0) :
    (∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal (timeFactor m L w t *
        (t * portalActionHeat 0 1 t Q u / (portalEuclidean 1 (‖Q‖^2))^2))) =
    ENNReal.ofReal (L/(2*π^2*√(4*π))) *
      ∫⁻ v in Ioo (0:ℝ) 1, ENNReal.ofReal (v*(1-v)) *
        ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^(-(3:ℝ)/2)*
          exp (-(t*(m^2+v*(1-v)*‖Q‖^2))-L^2*w^2/(4*t))) := by
  rw [←wound_bubble m L w _ hl (sq_pos_of_pos (norm_pos_iff.mpr hq))]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [charged_trace ht Q hq u hQ,mul_div_assoc]

end UV.LocalLaws
