import UV.PhotonLimitPiece
import UV.PhotonLimitGuard

/-! Common integrable weight for the continuum and for every interpolant, with the physical Fourier normalization and a single elliptic smoothing. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
open UV.OpticalMoment.Model.Tower
namespace Mesh


def coeff:ℝ:=1/(2*(2*π)^3)
theorem coeff_pos:0<coeff:=by unfold coeff;positivity
def fuel (q:Spatial):=coeff*(smooth q^2*‖q‖⁻¹)
def wall (q:Spatial):=coeff*(4*(1024*guard q))
theorem wall_int:Integrable wall:=((guard_int.const_mul 1024).const_mul 4).const_mul coeff
theorem wall_pos (q:Spatial):0<wall q:=by
  have :=guard_pos q
  have :=coeff_pos
  unfold wall
  positivity

theorem fuel_nn (q:Spatial):0≤fuel q:=by unfold fuel coeff;positivity
theorem fuel_pos {q:Spatial} (a:q≠0):0<fuel q:=by unfold fuel smooth coeff;positivity
@[simp] theorem fuel_zero:fuel 0=0:=by simp [fuel]
theorem fuel_ct {q:Spatial} (a:q≠0):ContinuousAt fuel q:=by
  unfold fuel smooth
  fun_prop (disch:=positivity)
theorem fuel_m:Measurable fuel:=by unfold fuel smooth;fun_prop

theorem fuel_int:Integrable fuel:=by
  apply ((guard_int.const_mul 4).const_mul coeff).mono' fuel_m.aestronglyMeasurable
  filter_upwards with q
  rw [Real.norm_of_nonneg (fuel_nn _)]
  exact mul_le_mul_of_nonneg_left (smooth_guard q) coeff_pos.le

theorem fuel_le {R:ℝ} (h:1≤R) {q:Spatial} (u:q≠0):fuel (snap R q)≤wall q:=
  mul_le_mul_of_nonneg_left ((smooth_guard _).trans
    (mul_le_mul_of_nonneg_left (guarded h u) (by positivity))) coeff_pos.le

theorem lift_eq (R:ℝ) (f:Mode→ℝ) (q:Spatial):
    (snap R q=0 ∧ lift R f q=0) ∨ ∃ k:Mode,snap R q=p R k ∧ lift R f q=f k:=by
  by_cases h:key R q=0
  · left
    exact ⟨(congrArg (mark R) h).trans (mark_zero _),by simp [lift,h,blank]⟩
  right
  exact ⟨⟨_,h⟩,mark_eq ..,blank_mode f ⟨_,h⟩⟩

theorem lift_abs {M:ℝ} (a:0≤M) {f:Mode→ℝ} (h:∀ k,|f k|≤M) (R:ℝ) (q:Spatial):
    |lift R f q|≤M:=by
  rcases lift_eq R f q with b|⟨k,_,e⟩
  · simpa [b.2] using a
  rw [e];exact h k

end Mesh
end Cell
end UV.PhotonLimit
