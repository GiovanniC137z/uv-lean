import UV.HeatLinkScoreFourth

/-! Identification of the operator coefficient on the full Hilbert space. The norm estimate includes charge zero with no division by the coupling. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.SlabPhoton.Periodic
open UV.HeatBulk.Variation
variable {a m R : ℝ}
open UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell Harmonics Source Volume
variable (hr : 0 < R) (hR : 1 ≤ R) (ha : 0 < a) (hm : 0 < m) (e : ℝ)
open ContinuousLinearMap

include hR
theorem fourth_all (x : Input) (w : weak a hm e ≤ 1/8) :
    |observed hr ha m e x - ‖x‖^2 - e^2*hess ha m (Variation.read hr ha x)| ≤
      improved a hm * e^4 * ‖x‖^2 := by
  have t := fourth hr hR ha hm e x (UV.PhotonLimit.slot_sum x).summable w
  rw [show free x = ‖x‖^2 from (UV.PhotonLimit.slot_sum x).tsum_eq] at t
  exact t

theorem all_residual (x : Input) (w : weak a hm e ≤ 1/8) (ne : e ≠ 0) :
    |⟪quotient hr hR ha hm e x,x⟫ - hess ha m (Variation.read hr ha x)| ≤
      improved a hm * e^2 * ‖x‖^2 := by
  rw [Volume.quotient,smul_apply,real_inner_smul_left,sub_apply,inner_sub_left,id_apply,
    cov_sq hr hR ha hm e (by linarith),real_inner_self_eq_norm_sq]
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero ne)
  rw [←abs_of_pos (sq_pos_of_ne_zero ne),←abs_mul,abs_of_pos (sq_pos_of_ne_zero ne),mul_sub,
    mul_inv_cancel_left₀ (pow_ne_zero _ ne)]
  exact (fourth_all hr hR ha hm e x w).trans_eq (by ring)

theorem all_operator (x : Input) :
    ⟪limitOp hr hR ha hm x,x⟫ = hess ha m (Variation.read hr ha x) := by
  have h := ((entry_limit hr hR ha hm x x).sub_const (hess ha m (Variation.read hr ha x))).abs
  have b := (limit_zero (improved a hm)).mul_const (‖x‖^2)
  rw [zero_mul] at b
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine le_of_tendsto_of_tendsto h b ?_
  filter_upwards [Volume.small a hm] with f l
  exact all_residual hr hR ha hm f x l.1 l.2

theorem improved_operator (w : weak a hm e ≤ 1/8) :
    ‖cov hr hR ha hm e - ContinuousLinearMap.id ℝ Input - e^2 • limitOp hr hR ha hm‖ ≤
      improved a hm * e^4 := by
  have v : weak a hm e < 1 := by linarith
  apply Operator.sharp _ (mul_nonneg (improved_nonneg hm) (by positivity))
  · intro x y
    simp only [sub_apply,smul_apply,inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,Volume.symmetric,id_apply]
    rw [cov_inner hr hR ha hm e v,
      real_inner_comm (cov hr hR ha hm e y) x,cov_inner hr hR ha hm e v,
      real_inner_comm (photon hr hR ha m e y)]
  intro x
  rw [sub_apply,inner_sub_left,smul_apply,real_inner_smul_left,
    all_operator,sub_apply,inner_sub_left,id_apply,cov_sq hr hR ha hm e v,
    real_inner_self_eq_norm_sq]
  exact fourth_all hr hR ha hm e x w


end UV.HeatBulk.Score
