import UV.OpticalEndpointBundleGram
import UV.OpticalEndpointBundleRouteCut
import UV.OpticalEndpointBundleReciprocity
import UV.OpticalEndpointBundleFlip

/-! Exact cut identity for the charged determinant. The correction is a mixed Gram determinant in the spatial Hilbert space. Neither translation invariance nor a common diagonalization is assumed. -/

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

variable {J P:Type} [Countable J] [DecidableEq J] [DecidableEq P]
  (c:HilbertBasis J ℂ (Lp ℂ 2 (M.half.spaceTime μ))) (d:HilbertBasis P ℂ (Lp ℂ 2 μ))

theorem reflected_slab (a:M.halved K false L) (e:M.halved K true R) :
    (M.offTerms K μ b).det=
    (M.half.offTerms L μ c).det*conj (M.half.offTerms R μ c).det*
      mixed d (M.half.relay μ L c) (M.half.relay μ R c) := by
  let H:=M.half
  let A:=H.offTerms L μ c
  let B:=H.retTerms μ R.dagger c
  let Q:=H.retTerms μ L c
  let Y:=H.relay μ L c
  let Z:=H.relay μ R c
  have y:=H.relay_square μ L c d
  have z:=H.relay_square μ R c d
  rw [←H.det_dual μ R c,←bridge_det d Y Z y z]
  apply gluing (M.bisector μ) A B (M.offTerms K μ b) (H.fwd L μ) (H.bwd L μ)
    (H.inlet μ) (H.depart μ L) (H.depart μ R.dagger) Q _ (H.retract μ)
    (H.off_live L μ c) (H.ret_live μ R.dagger c) (H.ret_live μ L c)
    (H.retract_inlet μ) _ _ (M.schur_cut μ K L R b a e c)
  · intro x
    rw [bridge_op,show Z.adjoint=H.relay μ R.dagger c from H.relay_adjoint μ R c]
    rfl
  · intro x
    exact DFunLike.congr_fun (H.off_op L μ c) x
  intro x
  exact DFunLike.congr_fun (H.ret_op μ L c) x

end Model

end UV.OpticalMoment
