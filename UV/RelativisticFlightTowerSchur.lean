import UV.RelativisticFlightTowerGap
import UV.RelativisticFlightTowerSquare

/-! Fredholm inverse and the two-sided system of particle and hole equations with their original signs. -/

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

def offTerms := Terms.fold b (R.fwd K μ) (R.bwd K μ)
    (operator_square_columns _ _ b) (operator_square_columns _ _ b)

theorem off_op : (R.offTerms K μ b).op=R.fwd K μ*R.bwd K μ :=
  Terms.fold_op _ _ _ _ _

theorem off_live : (R.offTerms K μ b).live := by
  let A:=R.offTerms K μ b
  refine nuclear_identity_sub_isUnit_of_injective A.v A.u A.cost ?_
  change Function.Injective (fun v=>v-(R.offTerms K μ b).op v)
  rw [off_op]
  exact R.off_injective K μ

theorem off_open :
    let solve:=(R.offTerms K μ b).solve (R.fwd K μ) (R.bwd K μ)
    let slots:=Terms.slots (R.fwd K μ) (R.bwd K μ)
    Function.LeftInverse solve slots ∧ Function.RightInverse solve slots :=
  Terms.dressed_slots _ _ _ (R.off_op K μ b) (R.off_live K μ b)

theorem off_norm : ‖(R.offTerms K μ b).res‖≤M.costRate K μ := by
  let A:=R.offTerms K μ b
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans (M.costRate_one K μ)) ?_
  intro x
  have h:=DFunLike.congr_fun (A.right (R.off_live K μ b)) x
  rw [R.off_op] at h
  change A.res x-R.fwd K μ (R.bwd K μ (A.res x))=x at h
  have t:=R.off_residual K μ (A.res x)
  rwa [h] at t

theorem off_det [Countable I] :
    ‖(R.offTerms K μ b).det‖≤exp (M.slab.real univ*M.chargeCost K μ) := by
  refine (minor_budget (M.spaceTime μ) b (R.fullEdge K.dagger true) (R.fullEdge K false)).trans
    (exp_le_exp.mpr ?_)
  have a:=R.total_kernel K.dagger μ true
  rw [M.cost_flip] at a
  have c:=add_le_add a (R.total_kernel K μ false)
  rw [←two_mul] at c
  exact (div_le_iff₀ (by norm_num: (0:ℝ)<2)).mpr (by rw [mul_comm _ 2];exact c)

end Rates
end Tower
end Model
end UV.OpticalMoment
