import UV.EvenDescent
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.Exponential

/-! A quantitative Puiseux remainder for `eq:massless-branch`. The estimate
is uniform on a punctured complex neighborhood and uses the actual principal
square root; it is not a formal substitution in a divergent series. -/

noncomputable section
open Complex Filter Set Metric
open scoped Topology

namespace UV

theorem principalSqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : principalSqrt z ≠ 0 := by
  intro hs
  have hh := principalSqrt_sq z
  rw [hs, zero_pow (by decide)] at hh
  exact hz hh.symm

theorem principalSqrt_norm_sq (z : ℂ) : ‖principalSqrt z‖ ^ 2 = ‖z‖ := by
  rw [← norm_pow, principalSqrt_sq]

def masslessStableCoefficient (a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(a : ℂ) * principalSqrt (-z)) / z

def masslessStableRemainder (a : ℝ) (z : ℂ) : ℂ :=
  masslessStableCoefficient a z - 1 / z - (a : ℂ) / principalSqrt (-z)

theorem masslessStableRemainder_eq (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    masslessStableRemainder a z =
      (Complex.exp (-(a : ℂ) * principalSqrt (-z)) - 1 +
        (a : ℂ) * principalSqrt (-z)) / z := by
  have hw := principalSqrt_ne_zero (neg_ne_zero.mpr hz)
  have hs := principalSqrt_sq (-z)
  unfold masslessStableRemainder masslessStableCoefficient
  field_simp [hz, hw]
  linear_combination -(a : ℂ) * hs

theorem massless_branch_exponent_norm_sq (a : ℝ) (z : ℂ) :
    ‖-(a : ℂ) * principalSqrt (-z)‖ ^ 2 = a ^ 2 * ‖z‖ := by
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, principalSqrt_norm_sq, norm_neg]

/-- Explicit uniform remainder bound; it implies the source's O(1) term. -/
theorem massless_branch_remainder_bound (a : ℝ) {z : ℂ} (hz : z ≠ 0)
    (hsmall : ‖-(a : ℂ) * principalSqrt (-z)‖ ≤ 1) :
    ‖masslessStableRemainder a z‖ ≤ a ^ 2 := by
  have he := Complex.norm_exp_sub_one_sub_id_le hsmall
  rw [massless_branch_exponent_norm_sq] at he
  rw [masslessStableRemainder_eq a hz, norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr
  simpa only [neg_mul, sub_neg_eq_add] using he

theorem massless_branch_remainder_bound_of_norm (a : ℝ) {z : ℂ} (hz : z ≠ 0)
    (hsmall : ‖z‖ ≤ (a ^ 2 + 1)⁻¹) :
    ‖masslessStableRemainder a z‖ ≤ a ^ 2 := by
  have hpos : 0 < a ^ 2 + 1 := by positivity
  have hh := mul_le_mul_of_nonneg_left hsmall hpos.le
  rw [mul_inv_cancel₀ hpos.ne'] at hh
  have hs := massless_branch_exponent_norm_sq a z
  apply massless_branch_remainder_bound a hz
  nlinarith [norm_nonneg (-(a : ℂ) * principalSqrt (-z)), norm_nonneg z]

/-- The literal principal-sheet Puiseux statement
exp(-a sqrt(-z))/z = 1/z + a/sqrt(-z) + O(1). -/
theorem massless_branch_puiseux (a : ℝ) :
    (fun z : ℂ => masslessStableCoefficient a z - 1 / z -
      (a : ℂ) / principalSqrt (-z)) =O[𝓝[≠] (0 : ℂ)] (fun _ => (1 : ℂ)) := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨a ^ 2, ?_⟩
  have hpos : 0 < (a ^ 2 + 1)⁻¹ := by positivity
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hpos)] with z hz hb
  have hz0 : z ≠ 0 := by simpa using hz
  have hn : ‖z‖ < (a ^ 2 + 1)⁻¹ := by simpa [mem_ball, dist_eq_norm] using hb
  simpa only [norm_one, mul_one] using massless_branch_remainder_bound_of_norm a hz0 hn.le

end UV
