import UV.OpticalEndpointGapMinimum

/-! Two elementary bounds for the exponential and polynomial prices. The small coefficient in front of the clock or the square of the inverse minimum is chosen by the proof. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Gap
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone

theorem absorb_quarter (A x:ℝ) {ε:ℝ} (he:0<ε) :
    A*(4*x^4)≤4*A^2/ε+ε*x^8 := by
  rw [←sub_le_iff_le_add,le_div_iff₀ he]
  nlinarith only [sq_nonneg (2*A-ε*x^4)]

theorem absorb_loop (A:ℝ) {ε:ℝ} (he:0<ε) {x:ℝ} (hx:0≤x) :
    A*x^(3/2:ℝ)≤|A| * (|A|/ε)^3+ε*x^2 := by
  have e: x^(3/2:ℝ)=(sqrt x)^3 := by
    rw [sqrt_eq_rpow,←rpow_mul_natCast hx];norm_num
  rw [e]
  apply (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity : 0≤sqrt x^3)).trans
  rcases le_total (sqrt x) (|A|/ε) with b|b
  · apply le_trans _ (le_add_of_nonneg_right (by positivity : 0≤ε*x^2))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) b _) (abs_nonneg _)
  · apply le_trans _ (le_add_of_nonneg_left (by positivity : 0≤|A| * (|A|/ε)^3))
    refine (mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp b)
      (by positivity : 0≤sqrt x^3)).trans_eq ?_
    rw [show sqrt x*ε*sqrt x^3=ε*(sqrt x^2)^2 by ring,sq_sqrt hx]

theorem exp_power (n:ℕ) {ε:ℝ} (he:0<ε) {x:ℝ} (hx:0≤x) :
    x^n≤((n.factorial:ℝ)/ε^n)*exp (ε*x) := by
  have h:=pow_div_factorial_le_exp (ε*x) (by positivity) n
  rw [mul_pow,div_le_iff₀ (by positivity),mul_comm] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact h.trans_eq (mul_comm _ _)

end Gap

end UV.OpticalMoment
