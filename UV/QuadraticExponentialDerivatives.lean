import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Exact first three derivatives of an exponential of a quadratic,
used for the Gaussian Ward cubic majorant. -/
noncomputable section
open Real

namespace UV

theorem quadratic_exponential_hasDerivAt (a b c x : ℝ) :
    HasDerivAt (fun y : ℝ => exp (a * y ^ 2 + b * y + c))
      ((2 * a * x + b) * exp (a * x ^ 2 + b * x + c)) x := by
  have hp := ((((hasDerivAt_id x).pow 2).const_mul a).add
    ((hasDerivAt_id x).const_mul b)).add_const c
  have h := hp.exp
  simp only [id_eq, mul_one, Pi.pow_apply, Pi.add_apply] at h
  convert h using 1
  ring

theorem quadratic_exponential_first_hasDerivAt (a b c x : ℝ) :
    HasDerivAt (fun y : ℝ => (2 * a * y + b) * exp (a * y ^ 2 + b * y + c))
      (((2 * a * x + b) ^ 2 + 2 * a) * exp (a * x ^ 2 + b * x + c)) x := by
  have hl := ((hasDerivAt_id x).const_mul (2 * a)).add_const b
  have h := hl.mul (quadratic_exponential_hasDerivAt a b c x)
  simp only [id_eq, mul_one] at h
  convert h using 1
  ring

theorem quadratic_exponential_second_hasDerivAt (a b c x : ℝ) :
    HasDerivAt (fun y : ℝ => ((2 * a * y + b) ^ 2 + 2 * a) * exp (a * y ^ 2 + b * y + c))
      (((2 * a * x + b) ^ 3 + 6 * a * (2 * a * x + b)) * exp (a * x ^ 2 + b * x + c)) x := by
  have hl := ((hasDerivAt_id x).const_mul (2 * a)).add_const b
  have h := ((hl.pow 2).add_const (2 * a)).mul (quadratic_exponential_hasDerivAt a b c x)
  simp only [id_eq, mul_one, Pi.pow_apply] at h
  convert h using 1
  ring

theorem quadratic_exponential_third_derivative (a b c x : ℝ) :
    iteratedDeriv 3 (fun y : ℝ => exp (a * y ^ 2 + b * y + c)) x =
      ((2 * a * x + b) ^ 3 + 6 * a * (2 * a * x + b)) * exp (a * x ^ 2 + b * x + c) := by
  have h0 : deriv (fun y : ℝ => exp (a * y ^ 2 + b * y + c)) =
      fun y => (2 * a * y + b) * exp (a * y ^ 2 + b * y + c) := by
    funext y
    exact (quadratic_exponential_hasDerivAt a b c y).deriv
  have h1 : deriv (fun y : ℝ => (2 * a * y + b) * exp (a * y ^ 2 + b * y + c)) =
      fun y => ((2 * a * y + b) ^ 2 + 2 * a) * exp (a * y ^ 2 + b * y + c) := by
    funext y
    exact (quadratic_exponential_first_hasDerivAt a b c y).deriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, h0, h1]
  exact (quadratic_exponential_second_hasDerivAt a b c x).deriv

end UV
