import UV.HeatLinkScorePair

/-! The score covariance is positive semidefinite. Its norm and the polarized mean Hessian are controlled independently of the box. -/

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

variable (w : weak a hm e < 1) (x y : Input)

def varianceOp (w : weak a hm e < 1) : Volume.End :=
  (adjoint (instrument hr hR ha hm e w)).comp (instrument hr hR ha hm e w)

def averageOp (w : weak a hm e < 1) : Volume.End :=
  cov hr hR ha hm e - ContinuousLinearMap.id ℝ Input - varianceOp hr hR ha hm e w

theorem gram :
    ⟪varianceOp hr hR ha hm e w x,y⟫ =
      ⟪readingScore hr hR ha m e x,readingScore hr hR ha m e y⟫ := by
  rw [varianceOp,comp_apply,adjoint_inner_left]
  rfl

theorem variance_symmetric :
    ⟪varianceOp hr hR ha hm e w x,y⟫ = ⟪x,varianceOp hr hR ha hm e w y⟫ := by
  rw [gram,real_inner_comm (varianceOp hr hR ha hm e w y),gram,real_inner_comm]

theorem variance_bounds :
    0 ≤ ⟪varianceOp hr hR ha hm e w x,x⟫ ∧
      ⟪varianceOp hr hR ha hm e w x,x⟫ ≤ sharp (weak a hm e)*‖x‖^2 := by
  rw [gram,real_inner_self_eq_norm_sq]
  refine ⟨sq_nonneg _,?_⟩
  rw [reading_square,←(UV.PhotonLimit.slot_sum x).tsum_eq]
  exact (score_variance hr hR ha hm e x (UV.PhotonLimit.slot_sum x).summable w).2

theorem variance_norm :
    ‖varianceOp hr hR ha hm e w‖ ≤ sharp (weak a hm e) := by
  apply Operator.sharp _ (sharp_nn w) (variance_symmetric hr hR ha hm e w)
  intro u
  obtain ⟨p,q⟩ := variance_bounds hr hR ha hm e w u
  rwa [abs_of_nonneg p]

theorem average_symmetric :
    ⟪averageOp hr hR ha hm e w x,y⟫ = ⟪x,averageOp hr hR ha hm e w y⟫ := by
  simp only [averageOp,sub_apply,inner_sub_left,inner_sub_right,id_apply,variance_symmetric]
  rw [cov_inner hr hR ha hm e w,real_inner_comm (cov hr hR ha hm e y),
    cov_inner hr hR ha hm e w,real_inner_comm (photon hr hR ha m e y)]

theorem average_form :
    ⟪averageOp hr hR ha hm e w x,y⟫ =
      ∫ z, mixedH hr ha m e x y z ∂(Volume.density hr hR ha m e).lawMeasure := by
  simp only [averageOp,sub_apply,inner_sub_left,id_apply,gram,product]
  rw [cov_inner hr hR ha hm e w,mixed_covariance hr hR ha hm]
  ring

theorem average_sq :
    ⟪averageOp hr hR ha hm e w x,x⟫ = average hr hR ha m e x := by
  simp only [averageOp,sub_apply,inner_sub_left,id_apply,gram]
  rw [cov_inner hr hR ha hm e w,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,diagonal hr hR ha hm]
  change _ + _ + ‖readingScore hr hR ha m e x‖^2 - ‖x‖^2 - ‖readingScore hr hR ha m e x‖^2 = _
  ring


end UV.HeatBulk.Score
