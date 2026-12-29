import UV.OpticalEndpointBundleHalves

/-! The adjoint injections are orthogonal and reconstruct the original space-time vector. -/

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

theorem assemble (x:Lp ℂ 2 (M.spaceTime μ)) :
    (M.halfRead μ false).adjoint (M.halfRead μ false x)+
      (M.halfRead μ true).adjoint (M.halfRead μ true x)=x := by
  apply ext_inner_right ℂ
  intro w
  rw [inner_add_left,ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left,←M.block_pair]

theorem half_bijection (v w:Lp ℂ 2 (M.half.spaceTime μ)) :
    M.halfRead μ false ((M.halfRead μ false).adjoint v+(M.halfRead μ true).adjoint w)=v ∧
    M.halfRead μ true ((M.halfRead μ false).adjoint v+(M.halfRead μ true).adjoint w)=w := by
  obtain ⟨x,h,k⟩:=M.both_halves μ v w
  rw [←h,←k,M.assemble]
  exact ⟨rfl,rfl⟩

def bisector : Cut (Lp ℂ 2 (M.half.spaceTime μ)) (Lp ℂ 2 (M.spaceTime μ)) where
  L:=(M.halfRead μ false).adjoint
  R:=(M.halfRead μ true).adjoint
  l:=M.halfRead μ false
  r:=M.halfRead μ true
  ll x:=by simpa only [map_zero,add_zero] using (M.half_bijection μ x 0).1
  rr x:=by simpa only [map_zero,zero_add] using (M.half_bijection μ 0 x).2
  lr x:=by simpa only [map_zero,zero_add] using (M.half_bijection μ 0 x).1
  rl x:=by simpa only [map_zero,add_zero] using (M.half_bijection μ x 0).2

theorem reconstruct (v:Lp ℂ 2 (M.spaceTime μ)) (a c:Lp ℂ 2 (M.half.spaceTime μ))
    (l:M.halfRead μ false v=a) (r:M.halfRead μ true v=c) :
    v=(M.bisector μ).L a+(M.bisector μ).R c := by
  rw [←l,←r]
  exact (M.assemble μ v).symm

end Model

end UV.OpticalMoment
