import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.Deriv

/-! Bounded spectral multipliers on the positive ray, extended evenly.
Only values with x ≥ 0 enter the nonnegative spectral resolution. -/
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology BoundedContinuousFunction
namespace UV.NormalRay

def rate (M x : ℝ) := sqrt (|x|+M^2)
def symbol (M : ℝ) (n : ℕ) (r x : ℝ) := (-rate M x)^n * exp (-r*rate M x)

theorem der (M : ℝ) (n : ℕ) (r x : ℝ) :
    HasDerivAt (fun t => symbol M n t x) (symbol M (n+1) r x) r := by
  unfold symbol
  convert ((((hasDerivAt_id' r).neg.mul_const (rate M x)).exp).const_mul ((-rate M x)^n)) using 1
  simp only [Pi.neg_apply,pow_succ]
  ring

theorem envelope (M : ℝ) (n : ℕ) {a r : ℝ} (ha : 0<a) (hr : a≤r) (x : ℝ) :
    ‖symbol M n r x‖ ≤ (n.factorial:ℝ)/a^n := by
  have hy : 0≤rate M x := sqrt_nonneg _
  unfold symbol
  rw [norm_mul,norm_pow,norm_neg,Real.norm_of_nonneg hy,
    Real.norm_of_nonneg (exp_pos _).le,neg_mul,exp_neg,←div_eq_mul_inv]
  have h := (div_le_iff₀ (by positivity : 0<(n.factorial:ℝ))).mp
    (pow_div_factorial_le_exp (r*rate M x) (mul_nonneg (ha.le.trans hr) hy) n)
  rw [div_le_div_iff₀ (exp_pos _) (by positivity),mul_comm, mul_comm (n.factorial:ℝ)]
  rw [mul_pow] at h
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hr n) (by positivity)).trans h

def jet (M : ℝ) (n : ℕ) (r : ℝ) : ℝ →ᵇ ℝ :=
  if hr : 0<r then BoundedContinuousFunction.mkOfBound
    ⟨symbol M n r, by unfold symbol rate;fun_prop⟩ ((n.factorial:ℝ)/r^n*2)
    (fun x y => by
      rw [dist_eq_norm]
      apply (norm_sub_le _ _).trans
      rw [mul_two]
      exact add_le_add (envelope M n hr le_rfl x) (envelope M n hr le_rfl y))
  else if n=0 then 1 else 0

theorem jet_apply (M : ℝ) (n : ℕ) {r : ℝ} (hr : 0<r) (x : ℝ) :
    jet M n r x = symbol M n r x := by
  rw [jet,dif_pos hr]
  rfl

end UV.NormalRay
