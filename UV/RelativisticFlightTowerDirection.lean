import UV.RelativisticFlightTowerLift
import UV.RelativisticFlightTowerStepPair
import UV.RelativisticFlightTowerGatePair

/-! Adjoint symmetry on the interface, first for bounded tests and then on the full boundary Hilbert space. -/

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

theorem relay_tests (v w:AllStrength.Sample X) :
    ⟪R.relay K μ b (v.vec μ),w.vec μ⟫=⟪v.vec μ,R.relay K.dagger μ b (w.vec μ)⟫ := by
  obtain ⟨f,h⟩:=R.sample_solution K μ b v
  obtain ⟨g,k⟩:=R.sample_solution K.dagger μ b w
  let A:=R.retTerms K μ b
  let B:=R.retTerms K.dagger μ b
  let ρ:=M.spaceTime μ
  have p:A.res (R.inlet μ (v.vec μ))=f.vec ρ:=by rw [←h,Magnetic.undo A (R.ret_live K μ b)]
  have j:B.res (R.inlet μ (w.vec μ))=g.vec ρ:=by rw [←k,Magnetic.undo B (R.ret_live K.dagger μ b)]
  have l:⟪R.depart K μ (f.vec ρ),w.vec μ⟫=
      ⟪(K.applySpace μ f).vec ρ,R.inlet μ (w.vec μ)⟫:=by
    rw [←inner_conj_symm,←R.depart_pair K μ f (w.vec μ),inner_conj_symm]
  change ⟪R.depart K μ (A.res (R.inlet μ (v.vec μ))),w.vec μ⟫=⟪v.vec μ,R.depart K.dagger μ (B.res (R.inlet μ (w.vec μ)))⟫
  rw [p,j,l,←R.depart_pair K.dagger μ g (v.vec μ),←k,←h,inner_sub_right,inner_sub_left,
    M.space_duality K μ f g,R.schur_pair K μ b f g]

theorem relay_adjoint : (R.relay K μ b).adjoint=R.relay K.dagger μ b := by
  let U:=R.relay K μ b
  let V:=R.relay K.dagger μ b
  have a (v:AllStrength.Sample X) :
      (fun y=>⟪U (v.vec μ),y⟫)=(fun y=>⟪v.vec μ,V y⟫) :=
    sample_ext μ _ _ (continuous_const.inner continuous_id) (continuous_const.inner V.continuous)
      (R.relay_tests K μ b v)
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact congrFun (sample_ext μ (fun z=>⟪U z,y⟫) (fun z=>⟪z,V y⟫)
    (U.continuous.inner continuous_const) (continuous_id.inner continuous_const)
    (fun v=>congrFun (a v) y)) x

end Rates
end Tower
end Model
end UV.OpticalMoment
