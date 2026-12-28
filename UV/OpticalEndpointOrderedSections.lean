import UV.OpticalEndpointOrderedModes
import UV.ContinueTwoBandSlabRelativeDeterminant

/-! Canonical ordered boundary conditions and the limit of the two independent finite matrix sections. The proof is pathwise for every field sample. -/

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


open SlabKernel

theorem slot_inverse {t:ℝ} (h:t∈Icc 0 M.T) (f:ℝ→ℂ) :
    (∫ s,M.directSlot false t s*f s ∂M.slab)=orderedOnsiteSolution M.m 0 (fun _=>0) 0 f t ∧
    (∫ s,M.directSlot true t s*f s ∂M.slab)=orderedOnsiteSolution (-M.m) 0 (fun _=>0) M.T f t := by
  have v:=orderedOnsite_slab M.m 0 (fun _=>0) 0 M.T t h.1 h.2 f
  rw [intervalIntegral.integral_of_le M.ht.le,intervalIntegral.integral_of_le M.ht.le] at v
  exact v

theorem two_sections (small:2*|M.g|<M.m) (p:M.Path) (hp:M.inside p) (A:Flux) (e:ℝ)
    {I J:Type*} [Countable I] [DecidableEq I] [DecidableEq J]
    (b:HilbertBasis I ℂ (Lp ℂ 2 M.boxLaw)) (d:HilbertBasis J ℂ (Lp ℂ 2 M.boxLaw)) :
    let K:=M.slabHop p A e hp
    let U:=operator M.boxLaw (K false)
    let V:=operator M.boxLaw (K true)
    Tendsto (fun s:Finset I × Finset J=>
      (Matrix.fromBlocks 1 (schurBetween d b s.2 s.1 U) (schurBetween b d s.1 s.2 V) 1).det)
      atTop (𝓝 (M.realPartition p A e:ℂ)) := by
  intro K U V
  rw [realPartition,if_pos hp,←M.ordered_fredholm small p hp A e b]
  have u:=operator_square_columns M.boxLaw (K false) b
  have v:=operator_square_columns M.boxLaw (K true) b
  exact (twoBand_fredholm_independent_sections b d V U v u).congr
    fun _=>(Matrix.det_fromBlocks_one₁₁ _ _ _).symm

end Model

end UV.OpticalMoment
