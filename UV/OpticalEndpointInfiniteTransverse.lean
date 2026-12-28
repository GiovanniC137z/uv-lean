import UV.OpticalEndpointInfiniteHigh
import UV.OpticalEndpointInfiniteSoft

/-! A transverse end with its exact propagator square root. The auxiliary power is returned to the same visit after frequency integration. -/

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


open ContinuousLoop

def cutTrans (h : ℝ) (s : Bool) (r k ν : ℝ) :=
  M.atScale h r k*(gain s k ν*twoBandFrequencyBound k ν)/unitEnd h s k

def transLimit (h : ℝ) := (2+M.highPrice h)*π

theorem trans_limit_nn (h : ℝ) : 0≤M.transLimit h :=
  mul_nonneg (add_nonneg (by norm_num) (M.high_price_nn _)) pi_pos.le

theorem cut_low {h r k : ℝ} (hh : 0<h) (a : r∈Ioc (0:ℝ) 1) (hk : 0<k) (b : k≤1)
    (s : Bool) (ν : ℝ) :
    M.cutTrans h s r k ν^2≤2*twoBandFrequencyBound 1 ν^2 := by
  rw [cutTrans,div_pow,div_le_iff₀ (sq_pos_of_pos (unit_end_pos h s hk)),mul_pow,
    unitEnd,if_neg hk.ne',if_pos b]
  exact (mul_le_of_le_one_left (sq_nonneg _) (M.at_scale_unit hh a hk)).trans (soft_square hk b s ν)

theorem cut_high {h r k : ℝ} (hh : 0<h) (hl : h≤1) (a : r∈Ioc (0:ℝ) 1) (b : 1<k)
    (s : Bool) (ν : ℝ) :
    M.cutTrans h s r k ν^2≤M.highPrice h*k*twoBandFrequencyBound k ν^2 := by
  have p:=one_pos.trans b
  rw [cutTrans,gain,if_pos (Or.inr b),one_mul,div_pow,
    div_le_iff₀ (sq_pos_of_pos (unit_end_pos h s p)),unitEnd,if_neg p.ne',if_neg b.not_ge,
    sq_sqrt (by unfold ContinuousLoop.tail;positivity),tail_eq p,mul_pow]
  refine (mul_le_mul_of_nonneg_right (M.at_scale_tail hh hl a p) (sq_nonneg _)).trans_eq ?_
  field_simp

theorem cut_transverse {h r k : ℝ} (hh : 0<h) (hl : h≤1) (a : r∈Ioc (0:ℝ) 1) (hk : 0≤k)
    (s : Bool) :
    (∫⁻ ν,ENNReal.ofReal (M.cutTrans h s r k ν^2)) ≤ ENNReal.ofReal (M.transLimit h) := by
  rcases hk.eq_or_lt with rfl|p
  · simp [cutTrans,unitEnd]
  have t:=M.high_price_nn h
  rcases le_or_gt k 1 with b|b
  · refine (lintegral_mono fun ν=>ENNReal.ofReal_le_ofReal (M.cut_low hh a p b s ν)).trans ?_
    simp_rw [ENNReal.ofReal_mul (show (0:ℝ)≤2 by norm_num)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,frequency_mass one_pos,div_one,
      ←ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right t) pi_pos.le)
  · refine (lintegral_mono fun ν=>ENNReal.ofReal_le_ofReal (M.cut_high hh hl a b s ν)).trans ?_
    simp_rw [ENNReal.ofReal_mul (mul_nonneg t p.le)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,frequency_mass p,
      ←ENNReal.ofReal_mul (mul_nonneg t p.le),mul_assoc,mul_div_cancel₀ _ p.ne']
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by norm_num)) pi_pos.le)

end Model

end UV.OpticalMoment
