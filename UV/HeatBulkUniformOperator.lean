import UV.HeatBulkIdentity

/-! The operator-norm expansion at fixed positive depth and mass. There is one bound simultaneous in volume, charge in the weak interval, and test vector, including charge zero. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume

variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)

open scoped Classical
open ContinuousLinearMap


theorem at_zero:
    cov hr hR ha hm 0=ContinuousLinearMap.id ℝ Input:=by
  have d:weak a hm 0<1:=by simp [weak]
  have c (x:Input):⟪cov hr hR ha hm 0 x,x⟫=‖x‖^2:=by
    rw [cov_inner hr hR ha hm 0 d,real_inner_self_eq_norm_sq]
    obtain ⟨a,b⟩:=between hr hR ha hm 0 x d
    exact le_antisymm (by simpa [weak] using b d) (by simpa [weak] using a)
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply Operator.sharp _ le_rfl
  · intro x y
    rw [sub_apply,sub_apply,inner_sub_left,inner_sub_right,id_apply,id_apply,
      cov_inner hr hR ha hm 0 d,real_inner_comm (cov hr hR ha hm 0 y) x,
      cov_inner hr hR ha hm 0 d,real_inner_comm]
  intro x
  rw [sub_apply,inner_sub_left,id_apply,c,real_inner_self_eq_norm_sq,sub_self,abs_zero,zero_mul]

theorem bulk_uniform_four (w:weak a hm e≤1/8):
    ‖cov hr hR ha hm e-ContinuousLinearMap.id ℝ Input-e^2 • limitOp hr hR ha hm‖≤
      constant a hm*e^4:=by
  by_cases f:e=0
  · simp [f,at_zero]
  have p:=rate_limit hr hR ha hm e w f
  have i:=mul_le_mul_of_nonneg_left p (sq_nonneg e)
  rw [←Real.norm_of_nonneg (sq_nonneg e),←norm_smul,smul_sub,quotient,
     Real.norm_of_nonneg (sq_nonneg e),smul_inv_smul₀ (pow_ne_zero _ f)] at i
  exact i.trans_eq (by ring)

theorem operator_expansion:
    0≤constant a hm ∧ (∀ x y,⟪limitOp hr hR ha hm x,y⟫=⟪x,limitOp hr hR ha hm y⟫) ∧
    (∀ t u,⟪limitOp hr hR ha hm (trunc t u),trunc t u⟫=jacobi (m:=m) hr ha t u) ∧
    ∀ charge,weak a hm charge≤1/8→
      (∀ x y,⟪cov hr hR ha hm charge x,y⟫=⟪photon hr hR ha m charge x,photon hr hR ha m charge y⟫) ∧
      ‖cov hr hR ha hm charge-ContinuousLinearMap.id ℝ Input-
        charge^2 • limitOp hr hR ha hm‖≤constant a hm*charge^4:=
  ⟨constant_nn hm,symmetric hr hR ha hm,op_identity hr hR ha hm,fun charge w=>
    ⟨cov_inner hr hR ha hm charge (by linarith),bulk_uniform_four hr hR ha hm charge w⟩⟩

end Volume
end UV.HeatBulk
