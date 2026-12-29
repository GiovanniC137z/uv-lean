import UV.RelativisticFlightTowerReturn

/-! Reflected and forward charged time slices are transposes with opposite sign, level by level. -/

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
variable (L:Entry X)

variable (f g:AllStrength.Sample (ℝ × X))

theorem reflected_step :
    ⟪(R.slotSample K μ true f).vec (M.spaceTime μ),(L.applySpace μ g).vec (M.spaceTime μ)⟫=
    -⟪(K.applySpace μ f).vec (M.spaceTime μ),(R.slotSample L μ false g).vec (M.spaceTime μ)⟫ := by
  rw [AllStrength.Sample.inner_time,AllStrength.Sample.inner_time,←integral_neg]
  apply integral_congr_ae
  refine ae_of_all _ fun x=>?_
  dsimp only
  rw [(R.slot_slice K μ f x).2,(R.slot_slice L μ g x).1,inner_neg_left,
    operator_transpose_pair (R.band x).slab (R.band x).forwardLeg]

theorem schur_pair :
    let ρ:=M.spaceTime μ
    ⟪(R.retTerms K μ b).op (f.vec ρ),(K.dagger.applySpace μ g).vec ρ⟫=
    ⟪(K.applySpace μ f).vec ρ,(R.retTerms K.dagger μ b).op (g.vec ρ)⟫ := by
  intro ρ
  let u:=R.slotSample K μ false f
  let v:=R.slotSample K.dagger μ false g
  rw [R.ret_op,R.ret_op,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    show R.bwd K.dagger μ=R.fullOp K μ true by rw [bwd,K.reverse]]
  change ⟪R.fullOp K.dagger μ true (R.fullOp K μ false (f.vec ρ)),_⟫=
    ⟪_,R.fullOp K μ true (R.fullOp K.dagger μ false (g.vec ρ))⟫
  rw [←R.slot_vec K μ false f,←R.slot_vec K.dagger μ false g,
    ←R.slot_vec K.dagger μ true u,←R.slot_vec K μ true v,R.reflected_step K.dagger μ K.dagger u g,
    M.space_duality K.dagger μ u v,K.reverse]
  have z:=congrArg conj (R.reflected_step K μ K v f)
  simp only [map_neg,inner_conj_symm] at z
  exact z.symm

end Rates
end Tower
end Model
end UV.OpticalMoment
