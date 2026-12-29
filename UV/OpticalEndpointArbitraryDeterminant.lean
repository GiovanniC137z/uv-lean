import UV.OpticalEndpointArbitraryKernel
import UV.OpticalEndpointArbitraryReality

/-! Strict positivity of the onsite determinant before integrating out any real background. Both finite sections may tend independently to the full Hilbert space. -/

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

omit [DecidableEq I] in
theorem full_trace_real (n:ℕ) :
    let V:=M.fullOp K.toEntry μ true
    let U:=M.fullOp K.toEntry μ false
    schurCycleTrace b V U n=conj (schurCycleTrace b V U n) := by
  intro V U
  have e:schurCycleTrace b V U n=M.fullCycle K μ n :=
    (schur_cycle_position _ b (M.fullEdge K.toEntry false) (M.fullEdge K.toEntry true) n).trans
      (M.full_position K μ n)
  rw [e]
  exact M.full_real K μ n

def slabPartition :=
  (schurNuclearDet (fun i=>(M.fullOp K.toEntry μ true).adjoint (b i))
    (fun i=>M.fullOp K.toEntry μ false (b i))).re

theorem slab_strict : 0<M.slabPartition K μ b :=
  characteristic_pos b _ _ (operator_square_columns _ _ b) (operator_square_columns _ _ b)
    (M.full_trace_real K μ b) (M.full_injective K μ)

theorem slab_real :
    schurNuclearDet (fun i=>(M.fullOp K.toEntry μ true).adjoint (b i))
      (fun i=>M.fullOp K.toEntry μ false (b i))=(M.slabPartition K μ b:ℂ) := by
  refine Complex.ext rfl ?_
  rw [Complex.ofReal_im]
  simpa only [AllStrength.characteristic,Complex.ofReal_one,one_smul] using
    characteristic_im b _ _ (operator_square_columns _ (M.fullEdge K.toEntry true) b)
      (operator_square_columns _ (M.fullEdge K.toEntry false) b) (M.full_trace_real K μ b) 1

theorem slab_sections {J:Type} [DecidableEq J] (d:HilbertBasis J ℂ (Lp ℂ 2 (M.spaceTime μ))) :
    let U:=M.fullOp K.toEntry μ false
    let V:=M.fullOp K.toEntry μ true
    Tendsto (fun s:Finset I × Finset J=>
      (Matrix.fromBlocks 1 (schurBetween d b s.2 s.1 U) (schurBetween b d s.1 s.2 V) 1).det)
      atTop (𝓝 (M.slabPartition K μ b:ℂ)) := by
  intro U V
  rw [←M.slab_real]
  exact (twoBand_fredholm_independent_sections b d V U (operator_square_columns _ _ b)
    (operator_square_columns _ _ b)).congr fun _=>(Matrix.det_fromBlocks_one₁₁ _ _ _).symm

omit [Countable I] in
theorem slab_basis_independent {J:Type} [DecidableEq J]
    (d:HilbertBasis J ℂ (Lp ℂ 2 (M.spaceTime μ))) :
    M.slabPartition K μ b=M.slabPartition K μ d := by
  exact congrArg Complex.re (schur_nuclear_basis_independent b d (M.fullOp K.toEntry μ true)
    (M.fullOp K.toEntry μ false) (operator_square_columns _ _ b) (operator_square_columns _ _ b)
    (operator_square_columns _ _ d) (operator_square_columns _ _ d))

end Model

end UV.OpticalMoment
