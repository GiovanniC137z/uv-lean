import UV.RelativisticFlightTowerSegments
import UV.RelativisticFlightTowerReturn

/-! The triangular cut identities in the two slot orientations. -/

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
variable {M:Model}
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Rates
variable {X:Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
  (R:Rates M X) (K:Entry X) (μ:Measure X) [IsFiniteMeasure μ]
variable (L W:Entry X)
variable {I:Type} [DecidableEq I] (b:HilbertBasis I ℂ (Lp ℂ 2 (M.spaceTime μ)))
open UV.ExpandedFredholm

variable (a:M.halved K false L) (d:M.halved K true W)
include a d

theorem back_left (x:Lp ℂ 2 (M.spaceTime μ)) :
    M.halfRead μ false (R.bwd K μ x)=
      across (M.bisector μ) (R.half.bwd L μ) (R.half.inlet μ) (R.half.depart W.dagger μ) x := by
  have e:=R.both_segments K.dagger μ L.dagger W.dagger false true x
    (M.halved_flip K L _ a) (M.halved_flip K W _ d)
  simp only [segmentOp,if_true,Bool.false_eq_true,if_false,←sub_eq_add_neg] at e
  exact e

theorem back_right (x:Lp ℂ 2 (M.spaceTime μ)) :
    M.halfRead μ true (R.bwd K μ x)= -R.half.fwd W.dagger μ (M.halfRead μ true x) := by
  have e:=R.both_segments K.dagger μ L.dagger W.dagger true true x
    (M.halved_flip K L _ a) (M.halved_flip K W _ d)
  simpa only [segmentOp,if_true,Bool.true_eq_false,if_false,zero_add] using e

theorem front_left (x:Lp ℂ 2 (M.spaceTime μ)) :
    M.halfRead μ false (R.fwd K μ x)=R.half.fwd L μ (M.halfRead μ false x) := by
  simpa only [segmentOp,if_true,Bool.false_eq_true,if_false,add_zero] using
    R.both_segments K μ L W false false x a d

theorem front_right (x:Lp ℂ 2 (M.spaceTime μ)) :
    M.halfRead μ true (R.fwd K μ x)=
      -R.half.fullOp W μ true (M.halfRead μ true x)+
      R.half.inlet μ (R.half.depart L μ (M.halfRead μ false x)) := by
  rw [add_comm]
  simpa only [segmentOp,if_true,Bool.true_eq_false,Bool.false_eq_true,if_false] using
    R.both_segments K μ L W true false x a d

theorem schur_cut {J:Type} [DecidableEq J] (c:HilbertBasis J ℂ (Lp ℂ 2 (M.half.spaceTime μ)))
    (x:Lp ℂ 2 (M.spaceTime μ)) :
    let C:=M.bisector μ
    let H:=R.half
    let g:=across C (H.bwd L μ) (H.inlet μ) (H.depart W.dagger μ)
    (R.offTerms K μ b).op x=C.L (H.fwd L μ (g x))+
      C.R ((H.retTerms W.dagger μ c).op (C.r x)+H.inlet μ (H.depart L μ (g x))) := by
  intro C H g
  rw [R.off_op,ContinuousLinearMap.mul_apply]
  apply M.reconstruct μ
  · rw [R.front_left K μ L W a d,R.back_left K μ L W a d]
  rw [R.front_right K μ L W a d,R.back_left K μ L W a d,R.back_right K μ L W a d,
    map_neg,neg_neg,H.ret_op,ContinuousLinearMap.mul_apply,
    show H.bwd W.dagger μ=H.fullOp W μ true by rw [bwd,W.reverse]]
  rfl

end Rates
end Tower
end Model
end UV.OpticalMoment
