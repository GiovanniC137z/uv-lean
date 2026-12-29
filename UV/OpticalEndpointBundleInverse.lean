import UV.OpticalEndpointBundleTotal
import UV.OpticalEndpointBundleResidual
import UV.OpticalEndpointArbitraryFold

/-! At any real strength the upper block and its spatial adjoint yield a bounded inverse. The absolute determinant and both inverse norms use only the time integral of the squared spatial Hilbert–Schmidt norm. -/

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

def offTerms := Terms.fold b (M.fwd K μ) (M.bwd K μ)
    (operator_square_columns _ _ b) (operator_square_columns _ _ b)

theorem off_op : (M.offTerms K μ b).op=M.fwd K μ*M.bwd K μ :=
  Terms.fold_op _ _ _ _ _

theorem off_live : (M.offTerms K μ b).live := by
  let A:=M.offTerms K μ b
  refine nuclear_identity_sub_isUnit_of_injective A.v A.u A.cost ?_
  change Function.Injective (fun v=>v-(M.offTerms K μ b).op v)
  rw [off_op]
  exact M.off_injective K μ

theorem off_open :
    let solve:=(M.offTerms K μ b).solve (M.fwd K μ) (M.bwd K μ)
    let slots:=Terms.slots (M.fwd K μ) (M.bwd K μ)
    Function.LeftInverse solve slots ∧ Function.RightInverse solve slots :=
  Terms.dressed_slots _ _ _ (M.off_op K μ b) (M.off_live K μ b)

theorem off_norm : ‖(M.offTerms K μ b).res‖≤M.costRate K μ := by
  let A:=M.offTerms K μ b
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans (M.costRate_one K μ)) ?_
  intro x
  have h:=DFunLike.congr_fun (A.right (M.off_live K μ b)) x
  rw [M.off_op] at h
  change A.res x-M.fwd K μ (M.bwd K μ (A.res x))=x at h
  have t:=M.off_residual K μ (A.res x)
  rwa [h] at t

theorem off_det [Countable I] :
    ‖(M.offTerms K μ b).det‖≤exp (M.slab.real univ*M.chargeCost K μ) := by
  refine (minor_budget (M.spaceTime μ) b (M.fullEdge K.dagger true) (M.fullEdge K false)).trans
    (exp_le_exp.mpr ?_)
  have a:=M.total_kernel K.dagger μ true
  rw [M.cost_flip] at a
  have c:=add_le_add a (M.total_kernel K μ false)
  rw [←two_mul] at c
  exact (div_le_iff₀ (by norm_num: (0:ℝ)<2)).mpr (by rw [mul_comm _ 2];exact c)

end Model

end UV.OpticalMoment
