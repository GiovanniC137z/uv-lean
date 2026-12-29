import UV.RelativisticFlightSeaEntry

/-! The time-integrated squared Hilbert–Schmidt spatial bills sum over all retained charged modes. Constants are independent of the length of a time restriction. -/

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
variable (D:PairSpecies d)

def spinMass (d:ℕ):=((spinCount d).prod (spinCount d)).real univ
theorem spinMass_nn (d:ℕ):0≤spinMass d:=measureReal_nonneg
def seaRate:=D.C^2*spinMass d*M.squareConstant
theorem sea_nn:0≤M.seaRate D:=mul_nonneg (mul_nonneg (sq_nonneg _) (spinMass_nn _)) M.squareConstant_nn

theorem spin_block (q:M.History) (k:Site) {t:ℝ} (a:t∈Ioc 0 M.T):
    blockBill (M.pairEntry D q k) (spinCount d) t≤
      D.C^2*spinMass d*M.envelope (q.1.val t) (M.charged k)^2:=by
  let K:=(M.pairEntry D q k).atTime t
  refine (integral_mono (Magnetic.square_int _ K) (integrable_const
    ((D.C*M.envelope (q.1.val t) (M.charged k))^2)) ?_).trans_eq ?_
  · intro z
    have h:=M.spin_cap D q k t z.1 z.2
    rw [M.clip_self (Ioc_subset_Icc_self a)] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h _
  rw [integral_const,smul_eq_mul,spinMass];ring

def bandCost (q:M.History) (k:Site):=M.chargeCost (M.pairEntry D q k) (spinCount d)
theorem band_nn (q:M.History) (k:Site):0≤M.bandCost D q k:=M.chargeCost_nn ..

theorem finite_bill (q:M.History) (h:M.inside q.1) (s:Finset Site):
    ∑ k∈s,M.bandCost D q k≤M.seaRate D*M.B q.1:=by
  unfold bandCost chargeCost
  have i (k:Site):=M.blockBill_int (M.pairEntry D q k) (spinCount d)
  rw [←integral_finset_sum _ fun k _=>i k]
  refine (integral_mono_ae (integrable_finset_sum _ fun k _=>i k)
    ((M.demand_int q.1).const_mul (M.seaRate D)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have b:=Ioc_subset_Icc_self ht
    obtain ⟨a,c⟩:=M.squared_envelope.choose_spec.2 (q.1.val t)
      ⟨q.1.property _ b,h _ b⟩ M.bias
    refine (Finset.sum_le_sum (fun k _=>M.spin_block D q k ht)).trans ?_
    rw [←Finset.mul_sum,seaRate,mul_assoc _ M.squareConstant]
    exact mul_le_mul_of_nonneg_left ((a.sum_le_tsum s (fun _ _=>sq_nonneg _)).trans c)
      (mul_nonneg (sq_nonneg _) (spinMass_nn _))
  rw [integral_const_mul,B,neutralRadialOccupation,intervalIntegral.integral_of_le M.ht.le]
  rfl

theorem band_le (q:M.History) (h:M.inside q.1) (k:Site):
    M.bandCost D q k≤M.seaRate D*M.B q.1:=by simpa using M.finite_bill D q h {k}

end Model

end UV.OpticalMoment
