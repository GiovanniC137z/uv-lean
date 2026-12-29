import UV.RelativisticFlightSeaVertex

/-! Summed Hilbert–Schmidt input for a differentiated charged slot, including a mark shared by the flight and the heat end and arbitrarily high contacts in either. -/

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
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength
variable {n:ℕ}
open SlabKernel
variable {d:ℕ}
namespace HeatFlight
variable {M} (A:M.HeatFlight n d)

def kernel (p:M.Shot n):strip d where
  val:=A.entry p
  measurable:=A.entry_m (p:=fun _=>p) measurable_const measurable_fst measurable_snd
  bound:=(A.bounded p).choose
  nonneg:=(A.bounded p).choose_spec.1
  bounded:=(A.bounded p).choose_spec.2

def ribbon:M.Ribbon n d where
  fee:=A.leg.fee.join A.hop.squareFee
  kernel:=A.kernel
  m:=A.entry_m measurable_fst.fst measurable_fst.snd measurable_snd
  pay u h x y a s:=by
    rw [tollOf,M.amount_join,mul_pow,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (A.hop.slide u h (Ioc_subset_Icc_self a) (A.y u) s) (sq_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _=>?_
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.majorant (u,k) h x y) _
end HeatFlight

end Model

end UV.OpticalMoment
