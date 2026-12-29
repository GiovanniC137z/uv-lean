import UV.OpticalEndpointBundleReturn
import UV.OpticalEndpointBundleProbes

/-! Strong measurability of the full interface conversion by testing the adjoint row against a countable basis. -/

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
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open SlabKernel AllStrength Magnetic
variable {Z X:Type} [MeasurableSpace Z] [MeasurableSpace X]
   {K:Z→Entry X} (μ:Measure X) [IsFiniteMeasure μ]
   {I:Type} [Countable I] [DecidableEq I] (b:HilbertBasis I ℂ (Lp ℂ 2 (M.spaceTime μ)))
variable {J:Type} [Countable J] (d:HilbertBasis J ℂ (Lp ℂ 2 μ))

include d in
theorem relay_action (a:Family K) :
    Action (fun z=>M.relay μ (K z) b) := by
  intro v
  apply from_coordinates d
  intro j
  simp only [relay,ContinuousLinearMap.comp_apply,M.ret_inverse,
    ←ContinuousLinearMap.adjoint_inner_left (M.depart μ _)]
  exact ((M.family_end_adj μ b d a false M.T (v:=fun _=>d j) stronglyMeasurable_const).inner
    (M.family_block μ b a true true (M.inlet μ v))).measurable

end Model

end UV.OpticalMoment
