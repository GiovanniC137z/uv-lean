import UV.RelativisticFlightTowerSum
import UV.RelativisticFlightEnd
import UV.MassTowerVisits

/-! Endpoint readout in the independent-visit action. The mean is taken exactly in the volume measure. A single bound applies at soft momenta and at infinity. -/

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

def profile (p:S):=MassTower.readout ‖p‖
theorem expected (p:S):profile p=∫ a:ℝ,exp (-a*‖p‖) ∂visits:=by
  rw [profile,MassTower.readout_laplace,visit_mass]
  rfl

theorem positive (p:S):0≤profile p:=by
  rw [expected];exact integral_nonneg fun _=>exp_nonneg _

theorem exp_unit (p:S) {a:ℝ} (h:0≤a):exp (-a*‖p‖)≤1:=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (norm_nonneg _))

theorem active (p:S):Integrable (fun a:ℝ=>exp (-a*‖p‖)) visits:=by
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards [visit_full] with a h
  rw [Real.norm_of_nonneg (exp_nonneg _)]
  exact exp_unit p h.1.le

theorem unit (p:S):profile p≤1:=by
  rw [expected]
  have h:=integral_mono_ae (active p) (integrable_const (1:ℝ))
    (visit_full.mono fun a h=>exp_unit p h.1.le)
  simpa using h

def allowance:ℝ:=2^15*(1+15*Gamma 15)
theorem gamma15:0<Gamma 15:=Gamma_pos_of_pos (by norm_num)
theorem allowance_pos:0<allowance:=by have := gamma15;unfold allowance;positivity
theorem one_L (p:S):1≤L p:=le_add_of_nonneg_right (norm_nonneg _)
theorem decay (p:S):profile p*L p^15≤allowance:=by
  have t:=gamma15
  have l:=L_pos p
  rcases le_total ‖p‖ 1 with h|h
  · refine (mul_le_mul (unit p) (pow_le_pow_left₀ l.le
      (show L p≤2 by unfold L;linarith) 15) (by positivity) zero_le_one).trans ?_
    unfold allowance;linarith
  have hp:0<‖p‖:=one_pos.trans_le h
  have q:profile p≤15*Gamma 15/‖p‖^15:=MassTower.readout_tail hp
  refine (mul_le_mul q (pow_le_pow_left₀ l.le
    (show L p≤2*‖p‖ by unfold L;linarith) 15) (by positivity) (by positivity)).trans ?_
  rw [mul_pow,mul_comm ((2:ℝ)^15),←mul_assoc,div_mul_cancel₀ _ (by positivity)]
  unfold allowance;linarith

theorem room (p:S) {r:ℝ} (b:r≤15):profile p*L p^r≤allowance:=by
  refine le_trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (one_L p) b)
    (positive p)) ?_
  simpa using decay p

end Visits
end Tower
end Model
end UV.OpticalMoment
