import UV.OpticalEndpointBundleSpend

/-! The cutoff in the dyadic majorant is a measurable scale chosen from the path minimum. Its exponential cost spends only a fractional inverse moment. -/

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


open Gap UV.NeutralTipCharge UV.OpticalCurrentCone

def levelCount (p:M.Path):ℕ := ⌈log (peak p)/log 2⌉₊

theorem level_m : Measurable M.levelCount := (peak_m.log.div_const _).nat_ceil

theorem level_ge (p:M.Path) : peak p≤(2:ℝ)^M.levelCount p := by
  rw [←Real.log_le_log_iff (peak_pos M.ht p) (by positivity),Real.log_pow]
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp (Nat.le_ceil _)

theorem level_lt (p:M.Path) (hi:M.inside p) :
    exp ((M.levelCount p:ℝ)/4)^2≤2*peak p := by
  have v:=peak_pos M.ht p
  have w:=Real.log_pos (by norm_num : (1:ℝ)<2)
  have d:=(Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (M.peak_one p hi)) w.le))
  have g:=(mul_lt_mul_of_pos_right d w)
  rw [add_mul,div_mul_cancel₀ _ w.ne',one_mul] at g
  change (M.levelCount p:ℝ)*log 2 < log (peak p)+log 2 at g
  rw [←exp_nat_mul,←Real.log_le_log_iff (Real.exp_pos _) (by positivity),
    Real.log_exp,Real.log_mul (by norm_num) v.ne']
  have a:=(mul_le_mul_of_nonneg_left (show (1:ℝ)/2≤log 2 by linarith [Real.log_two_gt_d9])
    (Nat.cast_nonneg (α:=ℝ) (M.levelCount p)))
  push_cast
  linarith

theorem level_cost (p:M.Path) (hp:Gap.envelope p≠⊤) (hi:M.inside p) :
    exp ((M.levelCount p:ℝ)/4) ≤ (1+rough p)^3 + (8*M.tipScale)⁻¹*M.fourthSpend p := by
  have a:=rough_nn p
  have b:=M.tipScale_pos
  have c:=M.fourth_nn p
  have e:2*peak p≤ (1+rough p)^3 * ((8*M.tipScale)⁻¹*M.fourthSpend p) := by
    rw [mul_left_comm _ (8*M.tipScale)⁻¹,le_inv_mul_iff₀ (by positivity)]
    convert M.peak_spend hp hi using 1
    ring
  have d:=(M.level_lt p hi).trans e
  have y:=show 0≤(1+rough p)^3+(8*M.tipScale)⁻¹*M.fourthSpend p by positivity
  apply le_of_sq_le_sq _ y
  nlinarith [sq_nonneg ((1+rough p)^3),sq_nonneg ((8*M.tipScale)⁻¹*M.fourthSpend p)]

end Model

end UV.OpticalMoment
