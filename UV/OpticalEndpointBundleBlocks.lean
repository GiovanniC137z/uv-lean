import UV.OpticalEndpointBundleInverse

/-! All four blocks of the two-sided inverse, including the off-diagonal minus signs required by the one-contact trace. -/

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
variable {X:Type} [MeasurableSpace X] (K:Entry X) (μ:Measure X) [IsFiniteMeasure μ]

variable {I:Type} [DecidableEq I] (b:HilbertBasis I ℂ (Lp ℂ 2 (M.spaceTime μ)))
open UV.ExpandedFredholm

def invBlock : Bool→Bool→Lp ℂ 2 (M.spaceTime μ)→L[ℂ]Lp ℂ 2 (M.spaceTime μ)
  | false,false=>(M.offTerms K μ b).res
  | false,true=> -((M.offTerms K μ b).res*M.fwd K μ)
  | true,false=> -(M.bwd K μ*(M.offTerms K μ b).res)
  | true,true=> 1+M.bwd K μ*(M.offTerms K μ b).res*M.fwd K μ

theorem block_formula (p:Lp ℂ 2 (M.spaceTime μ) × Lp ℂ 2 (M.spaceTime μ)) :
    (M.offTerms K μ b).solve (M.fwd K μ) (M.bwd K μ) p=
      (M.invBlock K μ b false false p.1+M.invBlock K μ b false true p.2,
       M.invBlock K μ b true false p.1+M.invBlock K μ b true true p.2) := by
  simp only [invBlock,Terms.solve,map_sub,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,
    Prod.mk.injEq]
  constructor <;> abel

def capRate:=1+Real.sqrt (M.slab.real univ*M.chargeCost K μ)
def blockRate:=1+M.capRate K μ*M.costRate K μ*M.capRate K μ

omit [IsFiniteMeasure μ] in
theorem capRate_one : 1≤M.capRate K μ :=le_add_of_nonneg_right (sqrt_nonneg _)

omit [IsFiniteMeasure μ] in
theorem blockRate_one : 1≤M.blockRate K μ := by
  have c:=zero_le_one.trans (M.costRate_one K μ)
  have d:=zero_le_one.trans (M.capRate_one K μ)
  exact le_add_of_nonneg_right (by positivity)

theorem block_bound (i j:Bool) : ‖M.invBlock K μ b i j‖≤M.blockRate K μ := by
  have c:=M.costRate_one K μ
  have d:=M.capRate_one K μ
  have h:=M.off_norm K μ b
  have u:‖M.fwd K μ‖≤M.capRate K μ:=(M.slot_op K μ false).trans (le_add_of_nonneg_left zero_le_one)
  have v:‖M.bwd K μ‖≤M.capRate K μ:=by
    have e:=M.slot_op K.dagger μ true
    rw [M.cost_flip] at e
    exact e.trans (le_add_of_nonneg_left zero_le_one)
  have w:=zero_le_one.trans c
  have q:=zero_le_one.trans d
  have a:=le_mul_of_one_le_left w d
  have t:=le_mul_of_one_le_right (mul_nonneg q w) d
  have y:‖M.bwd K μ*(M.offTerms K μ b).res‖≤M.capRate K μ*M.costRate K μ:=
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

end Model

end UV.OpticalMoment
