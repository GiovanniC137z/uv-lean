import UV.ScalarLaplace
import Mathlib.MeasureTheory.Integral.Gamma

/-! Exact natural moments on the positive half-line, including their L1
justification. These are used for actual proper-time Fubini calculations. -/
noncomputable section
open MeasureTheory Set Real

namespace UV

theorem exponential_natural_moment_integrable (n : ℕ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ => u ^ n * exp (-s * u)) (Ioi 0) := by
  simpa only [Real.rpow_natCast, Real.rpow_one] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1)
      (by have h := Nat.cast_nonneg (α := ℝ) n; linarith) le_rfl hs)

theorem exponential_natural_moment_integral (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ u : ℝ in Ioi 0, u ^ n * exp (-s * u)) = (n.factorial : ℝ) / s ^ (n + 1) := by
  have he := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (n : ℝ)) (by norm_num)
    (by have h := Nat.cast_nonneg (α := ℝ) n; linarith) hs
  simp only [Real.rpow_natCast, Real.rpow_one, div_one, mul_one,
    Real.Gamma_nat_eq_factorial] at he
  rw [he]
  rw [Real.rpow_neg hs.le, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by simp,
    Real.rpow_natCast]
  ring

end UV
