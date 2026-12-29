import UV.RelativisticFlightTowerProfile
import UV.RelativisticFlightCurrent

/-! The normalized transverse moment has enough decay left to pay a strictly positive fractional power at each end, at any fixed moment order. -/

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
open AllStrength SlabKernel
namespace Tower
namespace Visits
variable {n:ℕ}

def reserve:=Flight.constant M.d*M.T*allowance
def payment (p:S):=Flight.constant M.d*M.T*(profile p*L p)
def bound:=H M.d+reserve M

theorem base_nn:0≤Flight.constant M.d*M.T:=mul_nonneg (constant_nn _) M.ht.le
theorem reserve_nn:0≤reserve M:=mul_nonneg (base_nn M) allowance_pos.le
theorem pay_nn (p:S):0≤payment M p:=mul_nonneg (base_nn M)
  (mul_nonneg (positive _) (L_pos _).le)

theorem pay_le (p:S):payment M p≤reserve M:=by
  apply mul_le_mul_of_nonneg_left _ (base_nn M)
  simpa using room p (show (1:ℝ)≤15 by norm_num)
theorem above:H M.d≤bound M:=le_add_of_nonneg_right (reserve_nn M)
theorem plenty (p:S):payment M p≤bound M^2:=by
  have h:1≤bound M:=(H_one M.hd).trans (above M)
  have b:reserve M≤bound M:=le_add_of_nonneg_left (zero_le_one.trans (H_one M.hd))
  exact ((pay_le M _).trans b).trans (le_self_pow₀ h (by norm_num))

theorem boosted {a:ℝ} (g:(2*n:ℕ)*a≤1) (p:S):
    (L p^a)^(2*n)*payment M p≤reserve M:=by
  unfold payment reserve
  rw [mul_left_comm,←Real.rpow_mul_natCast (L_pos _).le,mul_left_comm _ (profile p),
    ←Real.rpow_add_one (L_pos _).ne']
  exact mul_le_mul_of_nonneg_left (room _ (by rw [mul_comm];linarith)) (base_nn M)

def flightFee (n:ℕ):=pairPrice n (bound M) (reserve M)
theorem flight_nn (n:ℕ):0≤flightFee M n:=by
  rw [flightFee,(pair_cost _ _ _ (reserve_nn M)).1,pow_mul]
  have := reserve_nn M
  positivity

theorem enhanced {a:ℝ} (g:(2*n:ℕ)*a≤1) (p:S):
    (L p^a)^(2*n)*pairPrice n (bound M) (payment M p)≤flightFee M n:=by
  rw [(pair_cost _ _ _ (pay_nn M p)).1,flightFee,(pair_cost _ _ _ (reserve_nn M)).1,
    mul_left_comm,mul_left_comm _ 4]
  apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (boosted M g p) (by norm_num))
  rw [pow_mul]
  positivity

end Visits
end Tower
end Model
end UV.OpticalMoment
