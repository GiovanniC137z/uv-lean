import UV.ZeroCollarGaussian
import UV.ZeroCollarShift

/-! A bilateral Gaussian differs from its continuous integral by at most one. The estimate also applies where the angular orbit collapses. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

open UV.ContinueNormalHolonomy

theorem theta_rectangle {v : ℝ} (hv : 0<v) : |normalTheta v 0-√(π/v)| ≤ 1 := by
  obtain ⟨hi,h₁,h₂⟩ := gauss_rectangle hv
  let f (j : ℤ) := exp (-v*((j:ℝ)-0)^2)
  have h : HasSum f (normalTheta v 0) := (gaussian_shift hv 0).hasSum
  have he : normalTheta v 0=1+2*∑' k,tailGauss v k := by
    have ha := h.nat_add_neg.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hb := (hi.hasSum.tendsto_sum_nat.const_mul 2).const_add 2
    have hc : normalTheta v 0+f 0=2+2*∑' k,tailGauss v k := by
      refine tendsto_nhds_unique ha (hb.congr' ?_)
      filter_upwards with n
      simp only [Function.comp_apply,Finset.sum_range_succ',f,tailGauss,Finset.mul_sum]
      push_cast
      simp only [sub_zero,neg_sq,zero_pow (by decide : (2:ℕ)≠0),mul_zero,Real.exp_zero,two_mul]
      ring
    rw [show f 0=1 by simp [f]] at hc
    linarith
  rw [he,abs_le]
  constructor <;> linarith

theorem theta_cell {s r : ℝ} (hs : 0<s) (hr : 0<r) :
    |s^4*normalTheta (s^8/r^8) 0-√π*r^4| ≤ s^4 := by
  have he : s^4*√(π/(s^8/r^8))=√π*r^4 := by
    rw [div_div_eq_mul_div,Real.sqrt_div (by positivity),Real.sqrt_mul Real.pi_pos.le,
      show r^8=(r^4)^2 by ring,show s^8=(s^4)^2 by ring,
      Real.sqrt_sq (by positivity),Real.sqrt_sq (by positivity)]
    field_simp
  rw [←he,←mul_sub,abs_mul,abs_of_pos (pow_pos hs 4)]
  exact mul_le_of_le_one_right (pow_nonneg hs.le _) (theta_rectangle (by positivity))

end UV.QuarticTrace