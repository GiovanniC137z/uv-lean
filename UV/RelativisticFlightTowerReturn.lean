import UV.RelativisticFlightTowerStart
import UV.RelativisticFlightTowerEnd
import UV.RelativisticFlightTowerFeed

/-! Both orders of the Schur product have the same determinant and an invertible characteristic operator. -/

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
variable {I:Type} [DecidableEq I] (b:HilbertBasis I ℂ (Lp ℂ 2 (M.spaceTime μ)))
open UV.ExpandedFredholm

def retTerms := Terms.fold b (R.bwd K μ) (R.fwd K μ)
    (operator_square_columns _ _ b) (operator_square_columns _ _ b)

theorem ret_op : (R.retTerms K μ b).op=R.bwd K μ*R.fwd K μ :=
  Terms.fold_op _ _ _ _ _

theorem ret_live : (R.retTerms K μ b).live := by
  apply live_of_fixed
  intro x h
  rw [R.ret_op,ContinuousLinearMap.mul_apply] at h
  have f:(R.offTerms K μ b).op (R.fwd K μ x)=R.fwd K μ x:=by
    rw [R.off_op,ContinuousLinearMap.mul_apply,h]
  rw [live_fixed _ (R.off_live K μ b) _ f,map_zero] at h
  exact h.symm

theorem ret_det : (R.retTerms K μ b).det=(R.offTerms K μ b).det :=
  schur_nuclear_exchange b b (R.fwd K μ) (R.bwd K μ)
    (operator_square_columns _ _ b) (operator_square_columns _ _ b)
    (operator_square_columns _ _ b) (operator_square_columns _ _ b)

def relay := (R.depart K μ).comp ((R.retTerms K μ b).res.comp (R.inlet μ))

end Rates
end Tower
end Model
end UV.OpticalMoment
