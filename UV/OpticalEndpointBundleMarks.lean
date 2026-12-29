import UV.OpticalEndpointBundleCycle
import UV.OpticalEndpointBundleBlocks
import UV.OpticalEndpointBundleFrame

/-! A marked directed slot and every multiplication by an undifferentiated inverse block have explicit Hilbert–Schmidt prices. No norm of a magnetic eigenfunction occurs. -/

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

def edgeBill := ENNReal.ofReal (sqrt (M.slab.real univ*M.chargeCost K μ))
def dressedSlot (i j k:Bool) (L:Entry X) := M.invBlock K μ b i j*M.fullOp L μ k
def blockBillE:=ENNReal.ofReal (M.blockRate K μ)
def dressedPrice (L:Entry X):=M.blockBillE K μ*M.edgeBill L μ

omit [IsFiniteMeasure μ] in
theorem edgeBill_ne : M.edgeBill K μ≠⊤:=ENNReal.ofReal_ne_top

omit [IsFiniteMeasure μ] in
theorem dressedPrice_ne (L:Entry X) : M.dressedPrice K μ L≠⊤:=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (M.edgeBill_ne L μ)

variable [Countable I]
omit [DecidableEq I] in
theorem directed_hs (i:Bool) : HS b (M.fullOp K μ i) (M.edgeBill K μ) := by
  rw [HS,edgeBill,←ENNReal.ofReal_pow (sqrt_nonneg _),sq_sqrt
    (mul_nonneg measureReal_nonneg (M.chargeCost_nn K μ))]
  have h:=ENNReal.ofReal_le_ofReal (M.total_kernel K μ i)
  rw [←square_columns _ b,ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _)
    (operator_square_columns _ _ _)] at h
  simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm] using h

theorem dressed_hs (i j k:Bool) (L:Entry X) :
    HS b (M.dressedSlot K μ b i j k L) (M.dressedPrice K μ L) := by
  refine ((M.directed_hs L μ b k).left b (M.invBlock K μ b i j)).mono b ?_
  apply mul_le_mul' _ le_rfl
  rw [←ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal (M.block_bound K μ b i j)

theorem one_contact (L:Entry X) :
    let A:=M.invBlock K μ b false false
    let U:=M.fwd K μ
    let V:=M.bwd K μ
    let P:=M.fullOp L μ false
    let Q:=M.fullOp L.dagger μ true
    M.invBlock K μ b false true*Q= -(A*U*Q) ∧
    M.invBlock K μ b true false*P= -(V*(A*P)) ∧
    HS b (A*U) (M.dressedPrice K μ K) ∧ HS b Q (M.edgeBill L.dagger μ) ∧
    HS b V (M.edgeBill K.dagger μ) ∧ HS b (A*P) (M.dressedPrice K μ L) := by
  refine ⟨neg_mul _ _,?_,M.dressed_hs K μ b false false false K,
    M.directed_hs _ μ b true,M.directed_hs _ μ b true,M.dressed_hs K μ b false false false L⟩
  simp only [invBlock,neg_mul,mul_assoc]

end Model

end UV.OpticalMoment
