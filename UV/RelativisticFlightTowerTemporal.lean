import UV.RelativisticFlightTowerTimeRead

/-! The deterministic charge readout gives fourteen powers after paying the uniform kinetic drift. The same estimate covers every internal mass. -/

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

def clockPrice:=(M.T+2)*allowance
theorem clockPrice_pos:0<clockPrice M:=mul_pos (by linarith [M.ht]) allowance_pos

theorem time_sharp (z:Photon):
    clockBound M z*L (M.momentum z.1)≤clockPrice M*L (M.momentum z.1)^(-(14:ℝ))*scalar M z:=by
  let p:=M.momentum z.1
  have h:profile p*L p≤allowance*L p^(-(14:ℝ)):=by
    rw [Real.rpow_neg (L_pos _).le,←div_eq_mul_inv,le_div_iff₀ (rpow_pos_of_pos (L_pos p) _)]
    rw [mul_assoc,mul_comm (L p),←Real.rpow_add_one (L_pos p).ne']
    exact room _ (by norm_num)
  unfold clockBound clockPrice
  apply le_trans (b:=(M.T+2)*(profile p*L p)*scalar M z)
  · dsimp [p]; exact le_of_eq (by ring)
  rw [mul_assoc (M.T+2) allowance]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by linarith [M.ht])) (scalar_nn ..)

theorem time_cover {a:ℝ} (q:a≤1) (z:Photon):
    clockBound M z*L (M.momentum z.1)≤clockPrice M*cover M a z:=by
  apply (time_sharp M z).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (clockPrice_pos M).le
  apply le_trans _ (charge_le M a z)
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le (one_L _) (by linarith)) (scalar_nn ..)

def timeFee (n:ℕ):=timePrice n M.T*clockPrice M^(2*n)
theorem time_nn (n:ℕ):0≤timeFee M n:=mul_nonneg (timePrice_nn ..) (pow_nonneg (clockPrice_pos M).le _)

theorem time_moment {m a:ℝ} (hm:0<m) (r:a≤1) (s u:ℝ) (z:Photon) (hn:0<n):
    (∫⁻ f,‖timeMark M s u z f‖ₑ^(2*n) ∂Flight.law m M.T)≤
      ENNReal.ofReal (timeFee M n*cover M a z^(2*n)):=by
  refine (temporal_even hm M.ht (M.momentum z.1) (sample_fixed M s u z) (sample_i M s u z)
    (fun _ h=>primitive_price M s u z h) hn).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [timeFee,mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (clock_nn M z) (L_pos _).le)
    (time_cover M r z) _) (timePrice_nn ..)

end Visits
end Tower
end Model
end UV.OpticalMoment
