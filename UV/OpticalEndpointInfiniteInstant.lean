import UV.OpticalEndpointInfiniteSoft

/-! After integrating an instantaneous pair in frequency, its ultraviolet price is paid by an ordinary occupation integral on the original path. -/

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

def instantaneous (h : ℝ) (s : Bool) (k : ℝ) :=
  scalarGain s k/k/unitEnd h s k

theorem instant_nn (h : ℝ) (s : Bool) {k : ℝ} (hk : 0≤k) :
    0 ≤ instantaneous h s k := by
  unfold instantaneous
  have u := unit_end_nn h s hk
  unfold scalarGain
  split <;> positivity

theorem instant_low (h : ℝ) (s : Bool) {k : ℝ} (p : 0<k) (a : k≤1) :
    instantaneous h s k=1 := by
  have m:=unit_end_pos h s p
  rw [instantaneous,scalar_gain p a,unitEnd,if_neg p.ne',if_pos a]
  rw [unitEnd,if_neg p.ne',if_pos a] at m
  exact div_self m.ne'

theorem instant_high (h : ℝ) (s : Bool) {k : ℝ} (b : 1<k) :
    instantaneous h s k^2=k^(1+h) := by
  have p:=one_pos.trans b
  rw [instantaneous,scalarGain,if_pos (Or.inr b),div_pow,unitEnd,if_neg p.ne',if_neg b.not_ge,
    sq_sqrt (by unfold ContinuousLoop.tail;positivity),tail_eq p,rpow_add p,rpow_one]
  field_simp

def instantPrice (h : ℝ) := 1+6/M.a^(1+h)

theorem instant_price_positive (h : ℝ) : 0<M.instantPrice h := by
  have a:=M.ha
  unfold instantPrice;positivity

theorem instant_payment {h r k : ℝ} (hh : 0<h) (hl : h≤1)
    (a : r∈Ioc (0:ℝ) 1) (p : 0≤k) (s : Bool) :
    instantaneous h s k^2*exp (-2*M.width r*k) ≤ M.instantPrice h*M.widened.E.rate r := by
  have u:=M.ha
  have v:=M.width_pos a.1
  have d:=M.widened.cost_one a.1
  have r₀:=a.1
  rcases p.eq_or_lt with rfl|q
  · simp only [instantaneous,div_zero,zero_div,zero_pow (by decide:2≠0),zero_mul]
    exact mul_nonneg (M.instant_price_positive _).le (zero_le_one.trans d)
  rcases le_or_gt k 1 with b|b
  · rw [instant_low _ _ q b,one_pow,one_mul]
    have t : 1≤M.instantPrice h := le_add_of_nonneg_right (by positivity)
    exact (exp_le_one_iff.mpr (by nlinarith [mul_pos v q])).trans (one_le_mul_of_one_le_of_one_le t d)
  rw [instant_high h s b]
  have e:=high_cap (mul_pos v q) (show 0≤1+h by linarith) (by linarith)
  rw [mul_rpow v.le q.le, mul_assoc] at e
  have x : M.E.γ*(1+h)≤M.widened.E.detPower := by
    rw [M.wider_power,Exponents.detPower]
    have g : M.E.γ≤M.E.α/2:=M.E.close
    nlinarith [M.E.hg,M.E.ha,M.spare_pos,mul_nonneg (Nat.cast_nonneg (α:=ℝ) M.E.b) M.E.ha.le]
  have z := (le_add_of_nonneg_left zero_le_one).trans (M.widened.E.dominates a.1 a.2 x)
  calc
    _ ≤ 6 / M.width r^(1+h) := by
      rw [le_div_iff₀ (by positivity),mul_comm,show -2*M.width r*k= -(2*(M.width r*k)) by ring]
      exact e
    _ = (6/M.a^(1+h))*r^(-(M.E.γ*(1+h))) := by
      rw [width,abs_of_pos r₀,mul_rpow u.le (by positivity),rpow_neg r₀.le,rpow_mul r₀.le]
      ring
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left zero_le_one) z
      (by positivity) (M.instant_price_positive _).le

end Model

end UV.OpticalMoment
