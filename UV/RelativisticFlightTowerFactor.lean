import UV.OpticalEndpointBundleGlued

/-! Cutting with a non-closed boundary range. An absolutely summable family of exit rows gives a determinant identity without a bounded inverse to the inlet. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open Product
namespace Model
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Factor
open UV.ExpandedFredholm
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G:Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

variable (T F:Terms G) (B:Terms H)
  {I:Type} [DecidableEq I] (d:HilbertBasis I ℂ H) (Y:H→L[ℂ]G) (Z:G→L[ℂ]H)
  (c:Summable (fun i=>‖Z.adjoint (d i)‖))

def back (c:Summable (fun i=>‖Z.adjoint (d i)‖)):Terms G where
  I:=I
  v i:=Z.adjoint (d i)
  u i:=Y (d i)
  cost:=(c.mul_right ‖Y‖).of_nonneg_of_le (fun _=>by positivity)
    fun i=>mul_le_mul_of_nonneg_left
      ((Y.le_opNorm _).trans_eq (by rw [d.orthonormal.1,mul_one])) (norm_nonneg _)

def forth (c:Summable (fun i=>‖Z.adjoint (d i)‖)):Terms H where
  I:=I
  v i:=Y.adjoint (Z.adjoint (d i))
  u:=d
  cost:=by
    simp only [d.orthonormal.1,mul_one]
    exact (c.mul_left _).of_nonneg_of_le (fun _=>by positivity) (fun _=>Y.adjoint.le_opNorm _)

include c
theorem back_op (v:G):(back d Y Z c).op v=Y (Z v):=by
  apply (expansion _ v).unique
  convert (d.hasSum_repr (Z v)).mapL Y using 1
  funext i
  simp only [back,HilbertBasis.repr_apply_apply,ContinuousLinearMap.adjoint_inner_left,map_smul]

theorem forth_op (v:H):(forth d Y Z c).op v=Z (Y v):=by
  apply (expansion _ v).unique
  convert d.hasSum_repr (Z (Y v)) using 1
  funext i
  simp only [forth,HilbertBasis.repr_apply_apply,ContinuousLinearMap.adjoint_inner_left]

theorem exchange:(back d Y Z c).det=(forth d Y Z c).det:=by
  unfold Terms.det schurNuclearDet
  refine tsum_congr fun s=>congrArg Matrix.det ?_
  funext i j
  simp only [back,forth,ContinuousLinearMap.adjoint_inner_left]

theorem cut_det (h:T.live) (f:∀ x,F.op x-T.op x=Y (Z x))
    (b:∀ x,Z (T.res (Y x))=B.op x) : F.det=T.det*B.det := by
  rw [Terms.relative_to T F h]
  have t:(forth d (T.res.comp Y) Z c).det=B.det:=by
    apply Terms.ext_det
    exact ContinuousLinearMap.ext fun x=>(forth_op _ _ _ _ _).trans (b x)
  rw [←t,←exchange]
  apply congrArg (T.det*·)
  apply Terms.ext_det
  rw [Terms.left_op]
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.mul_apply,Terms.plus_op,Terms.scaled_op,neg_one_smul,
    ←sub_eq_add_neg,ContinuousLinearMap.sub_apply,f,back_op]
  rfl

end Factor
end Tower
end Model
end UV.OpticalMoment
