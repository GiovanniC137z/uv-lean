import UV.RadialGaussianTaylor
import Mathlib.Analysis.Real.Pi.Bounds

/-! Kernel-checked decimal enclosures for both printed radial benchmarks.
Only finite Taylor sums and the library's proved rational pi enclosures
are used. Floating-point evaluation is not a premise. -/

noncomputable section
open Real

namespace UV

theorem sqrt_pi_decimal_enclosure :
    (1.772453850905516027 : ℝ) < Real.sqrt Real.pi ∧
      Real.sqrt Real.pi < 1.772453850905516028 := by
  have hs := Real.sq_sqrt Real.pi_pos.le
  have hn := Real.sqrt_nonneg Real.pi
  constructor <;> nlinarith [Real.pi_gt_d20, Real.pi_lt_d20]

theorem sqrt_half_pi_decimal_enclosure :
    (1.253314137315500251 : ℝ) < Real.sqrt (Real.pi / 2) ∧
      Real.sqrt (Real.pi / 2) < 1.253314137315500252 := by
  have hs := Real.sq_sqrt (show 0 ≤ Real.pi / 2 by positivity)
  have hn := Real.sqrt_nonneg (Real.pi / 2)
  constructor <;> nlinarith [Real.pi_gt_d20, Real.pi_lt_d20]

theorem radialGaussianTaylor_27_one :
    radialGaussianTaylor 27 1 1 =
      9255364577099479 / 8095594066560000 -
        (34145948343463919 / 60783751562526720) * Real.sqrt Real.pi := by
  norm_num [radialGaussianTaylor, Finset.sum_range_succ,
    radialGaussianMoment_succ_succ, radialGaussianMoment_one,
    radialGaussianMoment_zero, Nat.factorial]
  ring

theorem radialGaussianTaylor_28_one :
    radialGaussianTaylor 28 1 1 =
      242322272564059087 / 211957371924480000 -
        (34145948343463919 / 60783751562526720) * Real.sqrt Real.pi := by
  norm_num [radialGaussianTaylor, Finset.sum_range_succ,
    radialGaussianMoment_succ_succ, radialGaussianMoment_one,
    radialGaussianMoment_zero, Nat.factorial]
  ring

theorem radialGaussianTaylor_19_two :
    radialGaussianTaylor 19 2 (2 / 5) =
      28436207893972380767 / 210323638916015625000 -
        (732708602407216022857 / 18900000000000000000000) * Real.sqrt (Real.pi / 2) := by
  norm_num [radialGaussianTaylor, Finset.sum_range_succ,
    radialGaussianMoment_succ_succ, radialGaussianMoment_one,
    radialGaussianMoment_zero, Nat.factorial, -Real.sqrt_div]
  ring

theorem radialGaussianTaylor_20_two :
    radialGaussianTaylor 20 2 (2 / 5) =
      208444425148717297289 / 1541724205017089843750 -
        (732708602407216022857 / 18900000000000000000000) * Real.sqrt (Real.pi / 2) := by
  norm_num [radialGaussianTaylor, Finset.sum_range_succ,
    radialGaussianMoment_succ_succ, radialGaussianMoment_one,
    radialGaussianMoment_zero, Nat.factorial, -Real.sqrt_div]
  ring

/-- This interval certifies rounding to 0.147563809330584 at 15 decimal
places, for both the original integral and its proved erfc representation. -/
theorem radialEndpointIntegral_one_decimal :
    (0.1475638093305838 : ℝ) < radialEndpointIntegral 1 1 ∧
      radialEndpointIntegral 1 1 < 0.1475638093305839 := by
  have hlo := radialGaussianTaylor_signed_bound (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 1) 27
  have hhi := radialGaussianTaylor_signed_bound (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 1) 28
  rw [radialGaussianTaylor_27_one] at hlo
  rw [radialGaussianTaylor_28_one] at hhi
  norm_num only [pow_succ, neg_one_sq, one_pow, one_mul] at hlo hhi
  obtain ⟨hslo, hshi⟩ := sqrt_pi_decimal_enclosure
  constructor <;> linarith

/-- This interval certifies rounding to 0.086614103683222 at 15 decimal
places for the source's literal a=0.4, u=2 integral. -/
theorem radialEndpointIntegral_two_decimal :
    (0.0866141036832218 : ℝ) < radialEndpointIntegral 2 (2 / 5) ∧
      radialEndpointIntegral 2 (2 / 5) < 0.0866141036832220 := by
  have hlo := radialGaussianTaylor_signed_bound (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) ≤ 2 / 5) 19
  have hhi := radialGaussianTaylor_signed_bound (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) ≤ 2 / 5) 20
  rw [radialGaussianTaylor_19_two] at hlo
  rw [radialGaussianTaylor_20_two] at hhi
  norm_num only [pow_succ, neg_one_sq, one_pow, one_mul] at hlo hhi
  obtain ⟨hslo, hshi⟩ := sqrt_half_pi_decimal_enclosure
  constructor <;> linarith

end UV
