import UV.RelativisticFlightTowerFlip
import UV.RelativisticFlightTowerReturn

/-! The dual determinant on the reflected half. -/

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
variable [Countable I]

omit [DecidableEq I] in
theorem cycle_id (n:ℕ) :
    schurCycleTrace b (R.bwd K μ) (R.fwd K μ) n=R.cycle K μ n :=
  (schur_cycle_position _ b (R.fullEdge K false) (R.fullEdge K.dagger true) n).trans
    (R.cycle_position K μ n)

theorem det_dual : (R.retTerms K.dagger μ b).det=conj (R.offTerms K μ b).det := by
  rw [R.ret_det]
  have t (n:ℕ) : schurCycleTrace b (R.bwd K.dagger μ) (R.fwd K.dagger μ) n=
      conj (schurCycleTrace b (R.bwd K μ) (R.fwd K μ) n):=by
    rw [cycle_id,cycle_id,R.flux_cycle_flip]
  have h:=dual_characteristic b (R.bwd K μ) (R.fwd K μ)
    (operator_square_columns _ _ b) (operator_square_columns _ _ b)
    (R.bwd K.dagger μ) (R.fwd K.dagger μ)
    (operator_square_columns _ _ b) (operator_square_columns _ _ b) t 1
  simp only [map_one,AllStrength.characteristic,one_smul] at h
  exact h

end Rates
end Tower
end Model
end UV.OpticalMoment
