import UV.OpticalEndpointBundleDual
import UV.OpticalEndpointBundleFluxWord
import UV.OpticalEndpointBundleReturn

/-! Adjoint interchange of the two spatial entries conjugates the Fredholm determinant, without requiring the upper entry to be self-adjoint. -/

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

variable [Countable I]

omit [DecidableEq I] in
theorem cycle_id (n:ℕ) :
    schurCycleTrace b (M.bwd K μ) (M.fwd K μ) n=M.fluxCycle μ K n :=
  (schur_cycle_position _ b (M.fullEdge K false) (M.fullEdge K.dagger true) n).trans
    (M.flux_position μ K n)

theorem det_dual : (M.retTerms μ K.dagger b).det=conj (M.offTerms K μ b).det := by
  rw [M.ret_det]
  have t (n:ℕ) : schurCycleTrace b (M.bwd K.dagger μ) (M.fwd K.dagger μ) n=
      conj (schurCycleTrace b (M.bwd K μ) (M.fwd K μ) n):=by
    rw [cycle_id,cycle_id,M.flux_cycle_flip]
  have h:=dual_characteristic b (M.bwd K μ) (M.fwd K μ)
    (operator_square_columns _ _ b) (operator_square_columns _ _ b)
    (M.bwd K.dagger μ) (M.fwd K.dagger μ)
    (operator_square_columns _ _ b) (operator_square_columns _ _ b) t 1
  simp only [map_one,AllStrength.characteristic,one_smul] at h
  exact h

end Model

end UV.OpticalMoment
