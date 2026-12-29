import UV.OpticalEndpointArbitraryFold
import UV.OpticalEndpointArbitraryPhysical

/-! The same measurable, positive slab determinant and invertible Schur operator support all nuclear variations, also when the unperturbed hopping is large. -/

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





open SlabKernel AllStrength
variable {X:Type} [MeasurableSpace X] (K:Background X) (μ:Measure X) [IsFiniteMeasure μ]

variable {I:Type} [Countable I] [DecidableEq I] (b:HilbertBasis I ℂ (Lp ℂ 2 (M.spaceTime μ)))
open UV.ExpandedFredholm


def slabTerms := Terms.fold b (M.fullOp K.toEntry μ false) (M.fullOp K.toEntry μ true)
    (operator_square_columns _ _ b) (operator_square_columns _ _ b)

omit [Countable I] in
theorem slab_operator : (M.slabTerms K μ b).op=M.fullOp K.toEntry μ false*M.fullOp K.toEntry μ true :=
  Terms.fold_op _ _ _ _ _

omit [Countable I] in
theorem slab_live : (M.slabTerms K μ b).live := by
  let A:=M.slabTerms K μ b
  refine nuclear_identity_sub_isUnit_of_injective A.v A.u A.cost ?_
  change Function.Injective (fun v=>v-(M.slabTerms K μ b).op v)
  rw [slab_operator]
  simpa only [Complex.ofReal_one,one_smul,ContinuousLinearMap.mul_apply] using
    M.full_injective K μ 1 zero_le_one

omit [Countable I] in
theorem slab_open :
    let solve:=(M.slabTerms K μ b).solve (M.fullOp K.toEntry μ false) (M.fullOp K.toEntry μ true)
    let slots:=Terms.slots (M.fullOp K.toEntry μ false) (M.fullOp K.toEntry μ true)
    Function.LeftInverse solve slots ∧ Function.RightInverse solve slots :=
  Terms.dressed_slots _ _ _ (M.slab_operator K μ b) (M.slab_live K μ b)

theorem slab_relative (L:Background X) :
    let A:=M.slabTerms K μ b
    let B:=M.slabTerms L μ b
    (M.slabPartition L μ b:ℂ)=
      (M.slabPartition K μ b:ℂ)*((B.plus (A.scaled (-1))).left A.res).det := by
  rw [←M.slab_real K,←M.slab_real L]
  exact Terms.relative_to _ (M.slabTerms L μ b) (M.slab_live K μ b)

theorem slab_mark (B:Terms (Lp ℂ 2 (M.spaceTime μ))) :
    let A:=M.slabTerms K μ b
    HasDerivAt (fun z=>(A.path B z).det)
      ((M.slabPartition K μ b:ℂ)*(-(B.left A.res).tr)) 0 ∧
    HasDerivAt (fun z=>(A.path B z).res) (A.res*B.op*A.res) 0 := by
  intro A
  rw [←M.slab_real]
  exact ⟨A.response B _ (A.right (M.slab_live K μ b)),A.path_res B (M.slab_live K μ b)⟩

end Model

end UV.OpticalMoment
