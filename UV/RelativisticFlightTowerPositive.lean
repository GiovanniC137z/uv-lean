import UV.RelativisticFlightTowerLive
import UV.RelativisticFlightTowerReversal
import UV.RelativisticFlightTowerSchur

/-! The stationary one-mode vacuum determinant is strictly positive at all strengths. Both slots can be exhausted independently. -/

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

open SlabOrder
theorem cycle_position (n:ℕ) :
    let U:=R.fullEdge K false
    let V:=R.fullEdge K.dagger true
    (∫ x,∫ y,(oddChain (M.spaceTime μ) U V n).val x y*V.val y x
      ∂M.spaceTime μ ∂M.spaceTime μ)=R.cycle K μ n := by
  intro U V
  rw [closed_cycle_vertex_integral,cycle]
  apply integral_congr_ae
  refine ae_of_all _ fun v=>Finset.prod_congr rfl fun i _=>?_
  simp only [cycleSlot,finRotate_succ_apply,gate,fluxSpace]
  split <;> simp_all only [decide_true,decide_false] <;> rfl



variable {I:Type} [DecidableEq I] (b:HilbertBasis I ℂ (Lp ℂ 2 (M.spaceTime μ)))
open UV.ExpandedFredholm
variable [Countable I]
omit [DecidableEq I] in
theorem trace_real (a:held K) (n:ℕ) :
    let V:=R.fullOp K.dagger μ true
    let U:=R.fullOp K μ false
    schurCycleTrace b V U n=conj (schurCycleTrace b V U n) := by
  intro V U
  have e:schurCycleTrace b V U n=R.cycle K μ n :=
    (schur_cycle_position _ b (R.fullEdge K false) (R.fullEdge K.dagger true) n).trans
      (R.cycle_position K μ n)
  rw [e]
  exact R.cycle_real K μ a n

def partition :=
  (schurNuclearDet (fun i=>(R.fullOp K.dagger μ true).adjoint (b i))
    (fun i=>R.fullOp K μ false (b i))).re

theorem strict (a:held K) : 0<R.partition K μ b :=
  characteristic_pos b _ _ (operator_square_columns _ _ b) (operator_square_columns _ _ b)
    (R.trace_real K μ b a) (R.full_injective K μ)

theorem real_det (a:held K) :
    schurNuclearDet (fun i=>(R.fullOp K.dagger μ true).adjoint (b i))
      (fun i=>R.fullOp K μ false (b i))=(R.partition K μ b:ℂ) := by
  refine Complex.ext rfl ?_
  rw [Complex.ofReal_im]
  simpa only [AllStrength.characteristic,Complex.ofReal_one,one_smul] using
    characteristic_im b _ _ (operator_square_columns _ (R.fullEdge K.dagger true) b)
      (operator_square_columns _ (R.fullEdge K false) b) (R.trace_real K μ b a) 1

theorem sections (a:held K) {J:Type} [DecidableEq J] (d:HilbertBasis J ℂ (Lp ℂ 2 (M.spaceTime μ))) :
    let U:=R.fullOp K μ false
    let V:=R.fullOp K.dagger μ true
    Tendsto (fun s:Finset I × Finset J=>
      (Matrix.fromBlocks 1 (schurBetween d b s.2 s.1 U) (schurBetween b d s.1 s.2 V) 1).det)
      atTop (𝓝 (R.partition K μ b:ℂ)) := by
  intro U V
  rw [←R.real_det K μ b a]
  exact (twoBand_fredholm_independent_sections b d V U (operator_square_columns _ _ b)
    (operator_square_columns _ _ b)).congr fun _=>(Matrix.det_fromBlocks_one₁₁ _ _ _).symm

omit [Countable I] in
theorem independent {J:Type} [DecidableEq J]
    (d:HilbertBasis J ℂ (Lp ℂ 2 (M.spaceTime μ))) :
    R.partition K μ b=R.partition K μ d := by
  exact congrArg Complex.re (schur_nuclear_basis_independent b d (R.fullOp K.dagger μ true)
    (R.fullOp K μ false) (operator_square_columns _ _ b) (operator_square_columns _ _ b)
    (operator_square_columns _ _ d) (operator_square_columns _ _ d))

end Rates
end Tower
end Model
end UV.OpticalMoment
