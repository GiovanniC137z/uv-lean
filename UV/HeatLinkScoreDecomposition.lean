import UV.HeatLinkScoreRepresentation

/-! The full operator is the sum of the free covariance, the mean field Hessian and the positive score covariance. Control the two correction terms separately. -/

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

variable (w : weak a hm e < 1)

theorem operator_identity :
    cov hr hR ha hm e = ContinuousLinearMap.id ℝ Input +
      averageOp hr hR ha hm e w + varianceOp hr hR ha hm e w := by
  unfold averageOp
  abel

theorem average_norm :
    ‖averageOp hr hR ha hm e w‖ ≤ weak a hm e := by
  apply Operator.sharp _ (weak_nn hm e) (average_symmetric hr hR ha hm e w)
  intro x
  rw [average_sq,average,←(UV.PhotonLimit.slot_sum x).tsum_eq]
  haveI := (Volume.density hr hR ha m e).probability
  have b (z : Sample) : ‖fieldHess hr ha m e x z‖ ≤ weak a hm e * free x :=
    (maxwell_hessian hr hR ha hm e x (UV.PhotonLimit.slot_sum x).summable
      (realField hr ha z)).2.2
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono (integrable_hessian hr hR ha hm e x
      (UV.PhotonLimit.slot_sum x).summable).norm (integrable_const _) b).trans_eq
      (by simp [free]))

theorem average_remainder (h : weak a hm e ≤ 1/8) :
    ‖averageOp hr hR ha hm e w - e^2 • limitOp hr hR ha hm‖ ≤ loss a hm * e^4 := by
  apply Operator.sharp _ (mul_nonneg (loss_nn hm) (by positivity))
  · intro x y
    simp only [sub_apply,smul_apply,inner_sub_left,inner_sub_right,average_symmetric,
      real_inner_smul_left,real_inner_smul_right,Volume.symmetric]
  intro x
  rw [sub_apply,inner_sub_left,smul_apply,real_inner_smul_left,average_sq,all_operator,
    ←(UV.PhotonLimit.slot_sum x).tsum_eq]
  exact expected_hessian hr hR ha hm e x (UV.PhotonLimit.slot_sum x).summable h

theorem charge_sensitive (h : weak a hm e ≤ 1/8) :
    ‖cov hr hR ha hm e - ContinuousLinearMap.id ℝ Input - e^2 • limitOp hr hR ha hm‖ ≤
      loss a hm * e^4 + (weak a hm e)^2/(1-weak a hm e) := by
  have q : weak a hm e < 1 := by linarith
  have z := (norm_add_le _ _).trans (add_le_add (average_remainder hr hR ha hm e q h)
    (variance_norm hr hR ha hm e q))
  unfold averageOp at z
  rw [show cov hr hR ha hm e - ContinuousLinearMap.id ℝ Input - e^2 • limitOp hr hR ha hm =
    cov hr hR ha hm e - ContinuousLinearMap.id ℝ Input - varianceOp hr hR ha hm e q -
      e^2 • limitOp hr hR ha hm + varianceOp hr hR ha hm e q by abel]
  exact z


end UV.HeatBulk.Score
