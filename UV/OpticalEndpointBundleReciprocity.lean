import UV.OpticalEndpointBundleLiftSample
import UV.OpticalEndpointBundleAdjoint

/-! The spatial conversion at the cut of the reflected slab is precisely the adjoint conversion. Both resolvent equations are used before passage to general spatial L² data. -/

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

theorem relay_tests (v w:AllStrength.Sample X) :
    ⟪M.relay μ K b (v.vec μ),w.vec μ⟫=⟪v.vec μ,M.relay μ K.dagger b (w.vec μ)⟫ := by
  obtain ⟨f,h⟩:=M.sample_solution μ K b v
  obtain ⟨g,k⟩:=M.sample_solution μ K.dagger b w
  let A:=M.retTerms μ K b
  let B:=M.retTerms μ K.dagger b
  let ρ:=M.spaceTime μ
  have p:A.res (M.inlet μ (v.vec μ))=f.vec ρ:=by rw [←h,undo A (M.ret_live μ K b)]
  have j:B.res (M.inlet μ (w.vec μ))=g.vec ρ:=by rw [←k,undo B (M.ret_live μ K.dagger b)]
  have l:⟪M.depart μ K (f.vec ρ),w.vec μ⟫=
      ⟪(K.applySpace μ f).vec ρ,M.inlet μ (w.vec μ)⟫:=by
    rw [←inner_conj_symm,←M.depart_pair μ K f (w.vec μ),inner_conj_symm]
  change ⟪M.depart μ K (A.res (M.inlet μ (v.vec μ))),w.vec μ⟫=⟪v.vec μ,M.depart μ K.dagger (B.res (M.inlet μ (w.vec μ)))⟫
  rw [p,j,l,←M.depart_pair μ K.dagger g (v.vec μ),←k,←h,inner_sub_right,inner_sub_left,
    M.space_duality K μ f g,M.schur_pair μ K b f g]

theorem relay_adjoint : (M.relay μ K b).adjoint=M.relay μ K.dagger b := by
  let U:=M.relay μ K b
  let V:=M.relay μ K.dagger b
  have a (v:AllStrength.Sample X) :
      (fun y=>⟪U (v.vec μ),y⟫)=(fun y=>⟪v.vec μ,V y⟫) :=
    sample_ext μ _ _ (continuous_const.inner continuous_id) (continuous_const.inner V.continuous)
      (M.relay_tests μ K b v)
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact congrFun (sample_ext μ (fun z=>⟪U z,y⟫) (fun z=>⟪z,V y⟫)
    (U.continuous.inner continuous_const) (continuous_id.inner continuous_const)
    (fun v=>congrFun (a v) y)) x

end Model

end UV.OpticalMoment
