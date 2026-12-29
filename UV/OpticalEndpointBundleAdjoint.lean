import UV.OpticalEndpointBundleReturn

/-! Temporal duality on bounded samples with two different spatial entries. It gives an intertwining identity for the adjoint of the exchanged Schur product. -/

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

variable (f g:AllStrength.Sample (ℝ × X))

theorem reflected_step :
    ⟪(M.slotSample K μ true f).vec (M.spaceTime μ),(L.applySpace μ g).vec (M.spaceTime μ)⟫=
    -⟪(K.applySpace μ f).vec (M.spaceTime μ),(M.slotSample L μ false g).vec (M.spaceTime μ)⟫ := by
  rw [AllStrength.Sample.inner_time,AllStrength.Sample.inner_time,←integral_neg]
  apply integral_congr_ae
  refine ae_of_all _ fun x=>?_
  dsimp only
  rw [(M.slot_slice K μ f x).2,(M.slot_slice L μ g x).1,inner_neg_left,
    operator_transpose_pair M.slab M.forwardLeg]

theorem schur_pair :
    let ρ:=M.spaceTime μ
    ⟪(M.retTerms μ K b).op (f.vec ρ),(K.dagger.applySpace μ g).vec ρ⟫=
    ⟪(K.applySpace μ f).vec ρ,(M.retTerms μ K.dagger b).op (g.vec ρ)⟫ := by
  intro ρ
  let u:=M.slotSample K μ false f
  let v:=M.slotSample K.dagger μ false g
  rw [M.ret_op,M.ret_op,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    show M.bwd K.dagger μ=M.fullOp K μ true by rw [bwd,K.reverse]]
  change ⟪M.fullOp K.dagger μ true (M.fullOp K μ false (f.vec ρ)),_⟫=
    ⟪_,M.fullOp K μ true (M.fullOp K.dagger μ false (g.vec ρ))⟫
  rw [←M.slot_vec K μ false f,←M.slot_vec K.dagger μ false g,
    ←M.slot_vec K.dagger μ true u,←M.slot_vec K μ true v,M.reflected_step μ K.dagger K.dagger u g,
    M.space_duality K.dagger μ u v,K.reverse]
  have z:=congrArg conj (M.reflected_step μ K K v f)
  simp only [map_neg,inner_conj_symm] at z
  exact z.symm

end Model

end UV.OpticalMoment
