import UV.OpticalEndpointBundleSplitRows

/-! Exchanging the two Schur eliminations preserves the determinant. The exchanged resolvent is the lower diagonal inverse block. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open SlabKernel AllStrength Magnetic
variable {X:Type} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]
variable (K L R:Entry X)

variable {I:Type} [DecidableEq I] (b:HilbertBasis I ℂ (Lp ℂ 2 (M.spaceTime μ)))

def retTerms := Terms.fold b (M.bwd K μ) (M.fwd K μ)
    (operator_square_columns _ _ b) (operator_square_columns _ _ b)

theorem ret_op : (M.retTerms μ K b).op=M.bwd K μ*M.fwd K μ :=
  Terms.fold_op _ _ _ _ _

theorem ret_live : (M.retTerms μ K b).live := by
  apply live_of_fixed
  intro x h
  rw [M.ret_op,ContinuousLinearMap.mul_apply] at h
  have f:(M.offTerms K μ b).op (M.fwd K μ x)=M.fwd K μ x:=by
    rw [M.off_op,ContinuousLinearMap.mul_apply,h]
  rw [live_fixed _ (M.off_live K μ b) _ f,map_zero] at h
  exact h.symm

theorem ret_det : (M.retTerms μ K b).det=(M.offTerms K μ b).det :=
  schur_nuclear_exchange b b (M.fwd K μ) (M.bwd K μ)
    (operator_square_columns _ _ b) (operator_square_columns _ _ b)
    (operator_square_columns _ _ b) (operator_square_columns _ _ b)

theorem ret_inverse : (M.retTerms μ K b).res=M.invBlock K μ b true true := by
  let A:=M.offTerms K μ b
  let B:=M.retTerms μ K b
  let U:=M.fwd K μ
  let V:=M.bwd K μ
  have e:(1-U*V)*A.res=1:=by
    rw [show U*V=A.op from (M.off_op K μ b).symm]
    exact A.right (M.off_live K μ b)
  have f:(1-B.op)*(1+V*A.res*U)=1:=by
    rw [show B.op=V*U from M.ret_op μ K b]
    calc
      _=1+V*((1-U*V)*A.res-1)*U:=by noncomm_ring
      _=1:=by rw [e,sub_self,mul_zero,zero_mul,add_zero]
  have k:=congrArg (B.res * ·) f
  dsimp only at k
  rw [←mul_assoc,B.left_inverse (M.ret_live μ K b),one_mul,mul_one] at k
  exact k.symm

def relay := (M.depart μ K).comp ((M.retTerms μ K b).res.comp (M.inlet μ))

end Model

end UV.OpticalMoment
