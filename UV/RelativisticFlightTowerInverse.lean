import UV.RelativisticFlightTowerSchur

/-! The four blocks at fixed spatial momentum. The same bound works for every translated momentum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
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

def invBlock : Bool→Bool→Lp ℂ 2 (M.spaceTime μ)→L[ℂ]Lp ℂ 2 (M.spaceTime μ)
  | false,false=>(R.offTerms K μ b).res
  | false,true=> -((R.offTerms K μ b).res*R.fwd K μ)
  | true,false=> -(R.bwd K μ*(R.offTerms K μ b).res)
  | true,true=> 1+R.bwd K μ*(R.offTerms K μ b).res*R.fwd K μ

theorem block_formula (p:Lp ℂ 2 (M.spaceTime μ) × Lp ℂ 2 (M.spaceTime μ)) :
    (R.offTerms K μ b).solve (R.fwd K μ) (R.bwd K μ) p=
      (R.invBlock K μ b false false p.1+R.invBlock K μ b false true p.2,
       R.invBlock K μ b true false p.1+R.invBlock K μ b true true p.2) := by
  simp only [invBlock,Terms.solve,map_sub,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,
    Prod.mk.injEq]
  constructor <;> abel

theorem block_bound (i j:Bool) : ‖R.invBlock K μ b i j‖≤M.blockRate K μ := by
  have c:=M.costRate_one K μ
  have d:=M.capRate_one K μ
  have h:=R.off_norm K μ b
  have u:‖R.fwd K μ‖≤M.capRate K μ:=(R.slot_op K μ false).trans (le_add_of_nonneg_left zero_le_one)
  have v:‖R.bwd K μ‖≤M.capRate K μ:=by
    have e:=R.slot_op K.dagger μ true
    rw [M.cost_flip] at e
    exact e.trans (le_add_of_nonneg_left zero_le_one)
  have w:=zero_le_one.trans c
  have q:=zero_le_one.trans d
  have a:=le_mul_of_one_le_left w d
  have t:=le_mul_of_one_le_right (mul_nonneg q w) d
  have y:‖R.bwd K μ*(R.offTerms K μ b).res‖≤M.capRate K μ*M.costRate K μ:=
    (norm_mul_le _ _).trans (mul_le_mul v h (norm_nonneg _) q)
  unfold blockRate
  cases i <;> cases j
  · exact h.trans (a.trans (t.trans (le_add_of_nonneg_left zero_le_one)))
  · rw [invBlock,norm_neg]
    exact (norm_mul_le _ _).trans ((mul_le_mul (h.trans a) u (norm_nonneg _)
      (mul_nonneg q w)).trans (le_add_of_nonneg_left zero_le_one))
  · rw [invBlock,norm_neg]
    exact y.trans (t.trans (le_add_of_nonneg_left zero_le_one))
  · rw [invBlock]
    exact (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le
      ((norm_mul_le _ _).trans (mul_le_mul y u (norm_nonneg _) (mul_nonneg q w))))

end Rates
end Tower
end Model
end UV.OpticalMoment
