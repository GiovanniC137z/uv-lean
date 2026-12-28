import UV.OpticalEndpointInfiniteEnd

/-! At each transverse visit spend only a fractional radial power on the ultraviolet tail. The exponent is chosen after the finite number of labels is known. -/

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

def atScale (h r k : ℝ) := r^h*M.pulse r*exp (-(M.width r*k))

def highPrice (h : ℝ) := 6/(M.a^2*M.a^h)

theorem high_price_nn (h : ℝ) : 0≤M.highPrice h := by
  have a:=M.ha
  unfold highPrice;positivity

theorem at_scale_unit {h r k : ℝ} (hh : 0<h) (a : r∈Ioc (0:ℝ) 1) (p : 0<k) :
    M.atScale h r k ^2≤1 := by
  have v:=rpow_le_one a.1.le a.2 hh.le
  have w:=M.pulse_pos a.1
  have x:=a.1
  have t:=M.width_pos a.1
  exact pow_le_one₀ (by unfold atScale;positivity)
    (mul_le_one₀ (mul_le_one₀ v w.le (M.comparison a).2.2) (exp_nonneg _)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos t p).le)))

theorem scale_power {h r : ℝ} (hh : 0<h) (a : r∈Ioc (0:ℝ) 1) :
    (r^h)^2*M.a^h≤M.width r^h := by
  rw [width,abs_of_pos a.1,mul_rpow M.ha.le (rpow_nonneg a.1.le _),mul_comm,
    ←rpow_mul a.1.le,←rpow_mul_natCast a.1.le]
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg M.ha.le h)
  apply rpow_le_rpow_of_exponent_ge a.1 a.2
  push_cast
  nlinarith [M.width_exponent]

theorem at_scale_tail {h r k : ℝ} (hh : 0<h) (hl : h≤1) (a : r∈Ioc (0:ℝ) 1)
    (hk : 0<k) : M.atScale h r k ^2≤M.highPrice h*(k⁻¹)^2*(k^h)⁻¹ := by
  have b:=M.width_pos a.1
  have v:=M.pulse_pos a.1
  have d:=M.ha
  have q:=a.1
  have s:=pow_le_pow_left₀ (mul_pos d v).le (show M.a*M.pulse r≤M.width r from
    (M.comparison a).1) 2
  have t:=mul_le_mul s (M.scale_power hh a) (by positivity) (sq_nonneg _)
  have e:=high_cap (mul_pos b hk) (by linarith:0≤2+h) (by linarith)
  rw [rpow_add (mul_pos b hk),rpow_two,mul_rpow b.le hk.le,mul_pow] at e
  have f:= (mul_le_mul_of_nonneg_right t (show 0≤k^2*k^h*exp (-(2*(M.width r*k))) by
    positivity)).trans (le_trans (le_of_eq (by ring_nf)) e)
  unfold atScale highPrice
  rw [mul_pow,←exp_nat_mul]
  push_cast
  rw [mul_neg]
  field_simp
  convert f using 1
  ring_nf

end Model

end UV.OpticalMoment
