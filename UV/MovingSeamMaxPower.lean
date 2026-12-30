import UV.OpticalEndpointHopReversal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Scalar convexity estimates at every real order. All formulas include the possible zero of the running maximum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}

theorem power_step (hx : 0 ≤ x) {p : ℝ} (hp : 1 ≤ p) :
    x^p = x^(p-1) * x := by
  simpa only [sub_add_cancel,Real.rpow_one] using
    Real.rpow_add_of_nonneg hx (show 0 ≤ p-1 by linarith) (zero_le_one : (0:ℝ) ≤ 1)

theorem power_sq (hx : 0 ≤ x) (hs : 2 ≤ s) :
    x^s = x^(s-2) * x^2 := by
  have h := power_step hx (show 1 ≤ s-1 by linarith)
  rw [show s-1-1=s-2 by ring] at h
  rw [power_step hx (show 1 ≤ s by linarith),h]
  ring

theorem tangent (hx : 0 ≤ x) (hy : 0 ≤ y) {p : ℝ} (hp : 1 ≤ p) :
    x^p - y^p ≤ p * x^(p-1) * (x-y) := by
  rcases hx.eq_or_lt with rfl|hx
  · by_cases h : p = 1
    · simp [h]
    rw [Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (by exact sub_ne_zero.mpr h : p-1 ≠ 0)]
    simpa using neg_nonpos.mpr (Real.rpow_nonneg hy p)
  have t := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ y/x-1 by linarith [div_nonneg hy hx.le]) hp
  rw [show 1 + (y/x-1) = y/x by ring,Real.div_rpow hy hx.le,
    le_div_iff₀ (by positivity)] at t
  have he : (1+p*(y/x-1))*x^p = x^p - p*x^(p-1)*(x-y) := by
    rw [power_step hx.le hp]
    field_simp
    ring
  rw [he] at t
  linarith

theorem power_lip (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : x ≤ R) (hY : y ≤ R) {p : ℝ}
    (hp : 1 ≤ p) : |x^p-y^p| ≤ p * R^(p-1) * |x-y| := by
  have hR := hx.trans hX
  have H (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ≤ R) :
      u^p-v^p ≤ p*R^(p-1)*|u-v| := by
    refine (tangent hu hv hp).trans ?_
    apply (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : 0 ≤ p*u^(p-1))).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hu h (by linarith)) (by linarith)) (abs_nonneg _)
  exact abs_sub_le_iff.mpr ⟨H x y hx hy hX,by simpa only [abs_sub_comm y x] using H y x hy hx hY⟩

end UV.MovingChargedDepth.Maximal
