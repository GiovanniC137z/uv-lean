import UV.RelativisticFlightCurrent
import UV.OpticalEndpointBundlePathRate

/-! The temporal motion costs an extra (1+|p|)². The Coulomb row still integrates, since the full three-dimensional cost is proportional to the inverse cube of the optical height. -/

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

def travelC:ℝ:=(2*H M.d)^2*(26/M.d^2)/M.d
theorem travelC_nn:0≤M.travelC:=by have h:=M.hd;unfold travelC;positivity

def coulombRow (a:ℝ) (k:Site):ℝ≥0∞:=
  if k=0 then 0 else ENNReal.ofReal (exp (-(2*a*‖M.momentum k‖))/‖M.momentum k‖^2)
def flightK (k:Site):=ENNReal.ofReal ((L (M.momentum k))^2)

theorem gap_mul {k:Site} (b:k≠0):L (M.momentum k)≤H M.d*‖M.momentum k‖:=by
  rw [L,H,add_mul,one_mul,add_comm ‖M.momentum k‖]
  exact add_le_add ((le_inv_mul_iff₀ M.hd).mpr (by rw [mul_one];exact ordered_torus_gap M.hd M.gap b))
    le_rfl

theorem paid_row {a:ℝ} (ha:0<a) (k:Site):
    M.flightK k*M.coulombRow a k≤
      ENNReal.ofReal ((2*H M.d/a)^2)*M.coulombRow (a/2) k:=by
  by_cases b:k=0
  · simp [b,coulombRow]
  simp only [flightK,coulombRow,if_neg b,←ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  let y:=‖M.momentum k‖
  have j:0<y:=M.freq_pos b
  have r:0≤H M.d:=zero_le_one.trans (H_one M.hd)
  have e:L (M.momentum k)*exp (-(a*y/2))≤2*H M.d/a:=by
    refine (mul_le_mul_of_nonneg_right (M.gap_mul b) (exp_pos _).le).trans ?_
    have t:=mul_le_mul_of_nonneg_left (damp_one (a*y/2))
      (show 0≤2*H M.d/a by positivity)
    convert t using 1 <;> field_simp
    ring
  have q:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg (L_pos _).le (exp_pos _).le) e 2) (show 0≤exp (-(a*y))/y^2 by positivity)
  convert q using 1
  · rw [mul_pow,←Real.exp_nat_mul,←mul_div_assoc,←mul_div_assoc,mul_assoc _ (exp _) (exp _),←exp_add]
    unfold y;push_cast;ring_nf
  · unfold y;ring_nf

theorem paid_rows {a:ℝ} (ha:0<a):
    (∑' k,M.flightK k*M.coulombRow a k)≤ENNReal.ofReal (M.travelC*a⁻¹^3):=by
  refine (ENNReal.tsum_le_tsum (M.paid_row ha)).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl (ordered_torus_spatial_chord_budgets M.hd M.gap (half_pos ha)).2).trans_eq ?_
  have q:=M.hd
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  unfold travelC
  field_simp

theorem width_cube {r:ℝ} (a:0<r) (b:r≤1):
    (M.width r)⁻¹^3≤M.a⁻¹^3*M.E.rate r:=by
  have h:M.E.γ≤M.E.α/2:=M.E.close
  have l:3*M.E.γ≤M.E.detPower:=by
    unfold Exponents.detPower
    nlinarith [mul_nonneg (Nat.cast_nonneg M.E.b) M.E.ha.le]
  rw [width,abs_of_pos a,mul_inv_rev,mul_comm _ (M.a⁻¹),mul_pow,←rpow_neg a.le,
    ←rpow_mul_natCast a.le,show -M.E.γ*(↑(3:ℕ):ℝ)= -(3*M.E.γ) by push_cast;ring]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans
    (M.E.dominates a b l)) (pow_nonneg (inv_nonneg.mpr M.ha.le) _)

end Model

end UV.OpticalMoment
