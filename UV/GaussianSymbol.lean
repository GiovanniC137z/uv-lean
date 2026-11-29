import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Distribution.SchwartzSpace

/-! Gaussian directional derivatives and Schwartz decay in real inner
product spaces, shared by the spatial two-band and four-dimensional
sector-plane heat symbols. -/

noncomputable section
open MeasureTheory Real
open scoped ContDiff RealInnerProductSpace SchwartzMap
namespace UV.GaussianSymbol
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def exponent (σ : ℝ) (x : E) : ℝ := -(σ^2)*‖x‖^2

private theorem exponent_smooth (σ : ℝ) :
    ContDiff ℝ ∞ (exponent (E := E) σ) := by
  unfold exponent
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

private theorem exponent_derivative (σ : ℝ) :
    fderiv ℝ (exponent (E := E) σ) = fun x => (-(2*σ^2):ℝ) • innerSL ℝ x := by
  funext x
  have hEq : exponent (E := E) σ = fun x : E => -(σ^2) * inner ℝ x x := by
    funext x
    rw [real_inner_self_eq_norm_sq]
    rfl
  rw [hEq]
  change fderiv ℝ (fun y => -(σ^2) * inner ℝ (id y) (id y)) x = _
  rw [(((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (-(σ^2))).fderiv]
  ext u
  change -(σ^2)*(inner ℝ x u+inner ℝ u x) = -(2*σ^2)*inner ℝ x u
  rw [real_inner_comm x u]
  ring

private theorem exponent_derivative_norm (σ : ℝ) (j : ℕ) (hj : 1 ≤ j) (x : E) :
    ‖iteratedFDeriv ℝ j (exponent σ) x‖ ≤ ((1+2*σ^2)*(1+‖x‖))^j := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := (-(2*σ^2):ℝ) • innerSL ℝ
  have hNorm : ‖B‖ ≤ 2*σ^2 := by
    apply B.opNorm_le_bound (by positivity)
    intro y
    apply (B y).opNorm_le_bound (by positivity)
    intro z
    change ‖(-(2*σ^2):ℝ) * inner ℝ y z‖ ≤ (2*σ^2*‖y‖)*‖z‖
    have hNonneg : 0 ≤ (2*σ^2:ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hNonneg]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y z) hNonneg
  cases j with
  | zero => omega
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv, exponent_derivative]
    change ‖iteratedFDeriv ℝ j (⇑B) x‖ ≤ _
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero, pow_one]
      exact (B.le_opNorm x).trans ((mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)).trans (by
        nlinarith [norm_nonneg x, sq_nonneg σ]))
    | succ j =>
      rw [← norm_iteratedFDeriv_fderiv]
      have hB : fderiv ℝ (⇑B) = fun _ => B := funext fun _ => B.hasFDerivAt.fderiv
      rw [hB]
      cases j with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        apply hNorm.trans
        have hBase : 1+2*σ^2 ≤ (1+2*σ^2)*(1+‖x‖) := le_mul_of_one_le_right
          (by positivity) (by linarith [norm_nonneg x])
        have hSq := pow_le_pow_left₀ (show 0 ≤ 1+2*σ^2 by positivity) hBase 2
        exact (show 2*σ^2 ≤ (1+2*σ^2)^2 by nlinarith [sq_nonneg (2*σ^2)]).trans hSq
      | succ j =>
        simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
        positivity

private theorem exp_smooth (σ : ℝ) : ContDiff ℝ ∞ (fun x : E => Real.exp (exponent σ x)) :=
  Real.contDiff_exp.comp (exponent_smooth σ)

theorem gaussian_derivative_bound (σ : ℝ) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y : E => exp (-(σ^2*‖y‖^2))) x‖ ≤
      n.factorial*((1+2*σ^2)*(1+‖x‖))^n*exp (-(σ^2*‖x‖^2)) := by
  have hExp (j : ℕ) (_ : j ≤ n) : ‖iteratedFDeriv ℝ j Real.exp (exponent σ x)‖ ≤
      Real.exp (exponent σ x) := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hb := norm_iteratedFDeriv_comp_le (N := ∞) (n := n) Real.contDiff_exp
    (exponent_smooth σ) (by exact_mod_cast le_top) x hExp
    (fun j hj _ => exponent_derivative_norm σ j hj x)
  simpa only [Function.comp_def,exponent,← neg_mul,mul_assoc,mul_comm,mul_left_comm] using hb

/-- The unit-width Gaussian, with estimates for every Schwartz seminorm. -/
def gaussian : 𝓢(E,ℝ) where
  toFun x := exp (-‖x‖^2)
  smooth' := Real.contDiff_exp.comp (contDiff_norm_sq ℝ).neg
  decay' k n := by
    let N := k+n
    refine ⟨(n.factorial:ℝ)*3^n*(N.factorial:ℝ)*exp 2,fun x => ?_⟩
    let r := ‖x‖
    have hr : 0≤r := norm_nonneg _
    have h₁ : r ≤ 2+r^2 := by nlinarith [sq_nonneg (r-1/2)]
    have h₂ : 1+r ≤ 2+r^2 := by nlinarith [sq_nonneg (r-1/2)]
    have hpow : r^k*(1+r)^n ≤ (2+r^2)^N := by
      rw [show N=k+n from rfl,pow_add]
      exact mul_le_mul (pow_le_pow_left₀ hr h₁ k) (pow_le_pow_left₀ (by positivity) h₂ n) (by positivity) (by positivity)
    have hfac := pow_div_factorial_le_exp (2+r^2) (by positivity) N
    have hfac' := (div_le_iff₀ (show 0 < (N.factorial:ℝ) by positivity)).mp hfac
    have h := gaussian_derivative_bound (1:ℝ) n x
    norm_num at h
    calc
      _ ≤ r^k*((n.factorial:ℝ)*(3*(1+r))^n*exp (-r^2)) := mul_le_mul_of_nonneg_left h (pow_nonneg hr k)
      _ = ((n.factorial:ℝ)*3^n)*(r^k*(1+r)^n)*exp (-r^2) := by rw [mul_pow]; ring
      _ ≤ ((n.factorial:ℝ)*3^n)*(exp (2+r^2)*N.factorial)*exp (-r^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow.trans hfac') (by positivity)) (exp_pos _).le
      _ = _ := by rw [exp_add,exp_neg]; field_simp

end UV.GaussianSymbol
