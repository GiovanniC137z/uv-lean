import UV.OpticalEndpointBundleSquare

/-! The spatial Hilbert–Schmidt square costs the radial integral B, independently of the flux, the holonomy and the chosen frame. -/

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
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open AllStrength Magnetic UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
open scoped Classical
namespace Widened
variable {M} {p:M.Path} {a:ℝ} {F:SpinLift} (q:M.Widened p a F) (hi:M.inside p)
include q hi

open SlabKernel
theorem block {t:ℝ} (ht:t∈Ioc 0 M.T) :
    blockBill (q.entry hi) M.meshLaw t ≤ a^2*M.spatialConstant*M.demand p t := by
  let K:=(q.entry hi).atTime t
  have i:=Magnetic.square_int M.meshLaw K
  rw [blockBill,squareCost,integral_prod _ i]
  refine (integral_mono i.integral_prod_left
    (integrable_const (a^2*M.rowConstant*M.demand p t)) (fun x=>q.row hi ht x)).trans_eq ?_
  rw [integral_const,smul_eq_mul,spatialConstant]
  ring

theorem total :
    M.chargeCost (q.entry hi) M.meshLaw≤a^2*M.spatialConstant*M.B p := by
  refine (integral_mono_ae (M.blockBill_int (q.entry hi) M.meshLaw)
    ((M.demand_int p).const_mul (a^2*M.spatialConstant)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact q.block hi ht
  rw [integral_const_mul,B,neutralRadialOccupation,intervalIntegral.integral_of_le M.ht.le]
  rfl

end Widened

end Model

end UV.OpticalMoment
