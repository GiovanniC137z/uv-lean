import UV.OpticalEndpointBundleReturn

/-! The actual Volterra pair in the two inward charts. The lower leg crosses only from right to left and the upper only from left to right. -/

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

variable (a:M.halved K false L) (d:M.halved K true R)
include a d

theorem back_left (x:Lp ℂ 2 (M.spaceTime μ)) :
    M.halfRead μ false (M.bwd K μ x)=
      across (M.bisector μ) (M.half.bwd L μ) (M.half.inlet μ) (M.half.depart μ R.dagger) x := by
  have e:=M.both_segments μ K.dagger L.dagger R.dagger false true x
    (M.halved_flip K L _ a) (M.halved_flip K R _ d)
  simp only [segmentOp,if_true,Bool.false_eq_true,if_false,←sub_eq_add_neg] at e
  exact e

theorem back_right (x:Lp ℂ 2 (M.spaceTime μ)) :
    M.halfRead μ true (M.bwd K μ x)= -M.half.fwd R.dagger μ (M.halfRead μ true x) := by
  have e:=M.both_segments μ K.dagger L.dagger R.dagger true true x
    (M.halved_flip K L _ a) (M.halved_flip K R _ d)
  simpa only [segmentOp,if_true,Bool.true_eq_false,if_false,zero_add] using e

theorem front_left (x:Lp ℂ 2 (M.spaceTime μ)) :
    M.halfRead μ false (M.fwd K μ x)=M.half.fwd L μ (M.halfRead μ false x) := by
  simpa only [segmentOp,if_true,Bool.false_eq_true,if_false,add_zero] using
    M.both_segments μ K L R false false x a d

theorem front_right (x:Lp ℂ 2 (M.spaceTime μ)) :
    M.halfRead μ true (M.fwd K μ x)=
      -M.half.fullOp R μ true (M.halfRead μ true x)+
      M.half.inlet μ (M.half.depart μ L (M.halfRead μ false x)) := by
  rw [add_comm]
  simpa only [segmentOp,if_true,Bool.true_eq_false,Bool.false_eq_true,if_false] using
    M.both_segments μ K L R true false x a d

theorem schur_cut {J:Type} [DecidableEq J] (c:HilbertBasis J ℂ (Lp ℂ 2 (M.half.spaceTime μ)))
    (x:Lp ℂ 2 (M.spaceTime μ)) :
    let C:=M.bisector μ
    let H:=M.half
    let g:=across C (H.bwd L μ) (H.inlet μ) (H.depart μ R.dagger)
    (M.offTerms K μ b).op x=C.L (H.fwd L μ (g x))+
      C.R ((H.retTerms μ R.dagger c).op (C.r x)+H.inlet μ (H.depart μ L (g x))) := by
  intro C H g
  rw [M.off_op,ContinuousLinearMap.mul_apply]
  apply M.reconstruct μ
  · rw [M.front_left μ K L R a d,M.back_left μ K L R a d]
  rw [M.front_right μ K L R a d,M.back_left μ K L R a d,M.back_right μ K L R a d,
    map_neg,neg_neg,H.ret_op,ContinuousLinearMap.mul_apply,
    show H.bwd R.dagger μ=H.fullOp R μ true by rw [bwd,R.reverse]]
  rfl

end Model

end UV.OpticalMoment
