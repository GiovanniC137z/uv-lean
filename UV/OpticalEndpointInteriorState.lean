import UV.OpticalEndpointInteriorEnds

/-! The neutral slab is finite for arbitrary complex endpoints, and has strictly positive mass for every pair of nonzero endpoints. -/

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


theorem neutral_paid (v w : RadialL2) (P : Power) (C : ℝ) :
    (∫⁻ p,ENNReal.ofReal (exp (C*M.B p))*M.pay P p ∂M.neutralSlab v w)<⊤ := by
  obtain ⟨_,_,h⟩ := M.neutral_price P C
  exact (h v w).trans_lt ENNReal.ofReal_lt_top

theorem neutral_finite (v w : RadialL2) : IsFiniteMeasure (M.neutralSlab v w) := by
  have a := M.neutral_paid v w Power.unit 0
  simp only [zero_mul,exp_zero,ENNReal.ofReal_one,M.pay_one,mul_one,lintegral_one] at a
  exact ⟨a⟩

def neutralState {v w : RadialL2} (hv : v≠0) (hw : w≠0) : M.SlabState where
  ρ:=M.neutralSlab v w
  finite:=M.neutral_finite v w
  live:=M.ends_live hv hw
  wall:=(withDensity_absolutelyContinuous ..).ae_le M.good
  paid:=M.neutral_paid v w

end Model

end UV.OpticalMoment
