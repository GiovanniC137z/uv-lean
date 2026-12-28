import UV.OpticalEndpointInfiniteMargin

/-! Factor one spatial price into the two endpoint prices. At the harmonic momentum both ends are omitted. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

def unitEnd (h : ℝ) (s : Bool) (k : ℝ) :=
  if k=0 then 0 else if k≤1 then low s k else √(tail h k)

theorem unit_end_pos (h : ℝ) (s : Bool) {k : ℝ} (hk : 0<k) :
    0<unitEnd h s k := by
  rw [unitEnd,if_neg hk.ne']
  unfold low tail;split_ifs <;> positivity

theorem unit_end_nn (h : ℝ) (s : Bool) {k : ℝ} (hk : 0≤k) :
    0≤unitEnd h s k := by
  rcases hk.eq_or_lt with rfl|p
  · simp [unitEnd]
  exact (unit_end_pos h s p).le

theorem unit_end_m (h : ℝ) (s : Bool) : Measurable (unitEnd h s) := by
  have a : Measurable (low s) := by cases s; exact measurable_const;exact measurable_id.inv
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_id measurable_const) a
      (continuous_sqrt.measurable.comp (show Measurable (tail h) by unfold tail;fun_prop)))

theorem unit_end_pair (h : ℝ) (s d : Bool) {k : ℝ} (hk : 0≤k) :
    unitEnd h s k*unitEnd h d k=price h s d k := by
  simp only [unitEnd,price]
  split_ifs <;> first | exact zero_mul _ | rfl | exact mul_self_sqrt (by unfold tail;positivity)

theorem tail_eq {k : ℝ} (hk : 0<k) (h : ℝ) :
    tail h k=(k⁻¹)^2*k⁻¹*(k^h)⁻¹ := by
  rw [tail,Real.rpow_sub hk,rpow_neg hk.le,rpow_one]
  ring

theorem high_cap {x a : ℝ} (hx : 0<x) (ha : 0≤a) (hb : a≤3) :
    x^a*exp (-(2*x))≤6 := by
  have e : x^a≤6*exp (2*x) := by
    by_cases h : 1≤x
    · have t := Real.pow_div_factorial_le_exp x hx.le 3
      norm_num [Nat.factorial] at t
      have g : x^a≤x^3 := by
        simpa using rpow_le_rpow_of_exponent_le h hb
      linarith [exp_le_exp.mpr (show x≤2*x by linarith)]
    · have b : x^a≤1 := Real.rpow_le_one hx.le (le_of_not_ge h) ha
      linarith [one_le_exp_iff.mpr (show 0≤2*x by positivity)]
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  exact e

end ContinuousLoop

end UV.OpticalMoment
