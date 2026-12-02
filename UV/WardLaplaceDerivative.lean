import UV.WardCommonCutoff
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The actual derivative of a finite positive Laplace law at positive
argument, including the exact source constant 2/e. -/
noncomputable section
open MeasureTheory Filter Set Metric Real
open scoped Topology

namespace UV

theorem ward_sharp_exp_half_bound (x : ℝ) :
    x * exp (-x) ≤ (2 / exp 1) * exp (-x / 2) := by
  have h := Real.add_one_le_exp (x / 2 - 1)
  have hx : x ≤ 2 * exp (x / 2 - 1) := by linarith
  calc
    _ ≤ (2 * exp (x / 2 - 1)) * exp (-x) := mul_le_mul_of_nonneg_right hx (exp_nonneg _)
    _ = _ := by
      rw [mul_assoc, ← exp_add, show x / 2 - 1 + -x = -x / 2 - 1 by ring, exp_sub]
      ring

theorem nonnegative_laplace_first_moment_integrable (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) {u : ℝ} (hu : 0 < u) :
    Integrable (fun τ : ℝ => τ * exp (-τ * u)) ρ := by
  apply (integrable_const (1 / u : ℝ)).mono' (by fun_prop)
  filter_upwards [hp] with τ hτ
  rw [Real.norm_of_nonneg (mul_nonneg hτ (exp_nonneg _))]
  simpa only [pow_one, Nat.factorial_one, Nat.cast_one, mul_comm u τ, neg_mul]
    using pow_mul_exp_neg_le hu hτ 1

/-- Differentiation at positive argument requires only finite mass and
nonnegative support, with no unweighted first-moment assumption. -/
theorem nonnegative_laplace_hasDerivAt (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (laplace ρ) (-(∫ τ : ℝ, τ * exp (-τ * u) ∂ρ)) u := by
  have hε : 0 < u / 2 := half_pos hu
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v (τ : ℝ) => exp (-τ * v))
    (F' := fun v (τ : ℝ) => -(τ * exp (-τ * v)))
    (x₀ := u) (ε := u / 2) (μ := ρ) (bound := fun _ : ℝ => 2 / u) hε
    (Eventually.of_forall fun v => (by fun_prop : Continuous (fun τ : ℝ => exp (-τ * v))).aestronglyMeasurable)
    (nonnegative_laplace_integrable ρ hp hu.le)
    (by fun_prop : AEStronglyMeasurable (fun τ : ℝ => -(τ * exp (-τ * u))) ρ)
    (by
      filter_upwards [hp] with τ hτ
      intro v hv
      have hvu : u / 2 ≤ v := by
        have hd := mem_ball_iff_norm.mp hv
        rw [Real.norm_eq_abs] at hd
        have hl := (abs_lt.mp hd).1
        linarith
      rw [norm_neg, Real.norm_of_nonneg (mul_nonneg hτ (exp_nonneg _))]
      calc
        _ ≤ τ * exp (-τ * (u / 2)) := by
          apply mul_le_mul_of_nonneg_left _ hτ
          apply Real.exp_le_exp.mpr
          nlinarith
        _ ≤ 2 / u := by
          have hb := pow_mul_exp_neg_le hε hτ 1
          simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hb
          convert hb using 1 <;> ring)
    (integrable_const _)
    (Eventually.of_forall fun τ v _ => by
      have hd := (((hasDerivAt_id v).const_mul (-τ)).exp)
      simp only [id_eq, mul_one] at hd
      convert hd using 1
      ring)
  simpa only [laplace, integral_neg] using h.2

theorem wardLaplaceKernel_hasDerivAt (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (wardLaplaceKernel ρ a)
      (-(∫ τ : ℝ, τ * exp (-τ * (a ^ 2 * u)) ∂ρ) * a ^ 2) u := by
  have h := (nonnegative_laplace_hasDerivAt ρ hp
    (mul_pos (sq_pos_of_pos ha) hu)).comp u ((hasDerivAt_id u).const_mul (a ^ 2))
  simp only [mul_one] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hu] with v hv
  exact wardLaplaceKernel_eq ρ a hv.le

/-- The literal first equality in eq:Ward-CM-derivative, for the actual
kernel derivative and actual positive measure integral. -/
theorem wardLaplaceKernel_scaled_derivative (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    -u * deriv (wardLaplaceKernel ρ a) u =
      ∫ τ : ℝ, (a ^ 2 * τ * u) * exp (-(a ^ 2 * τ * u)) ∂ρ := by
  rw [(wardLaplaceKernel_hasDerivAt ρ hp ha hu).deriv]
  have he : (fun τ : ℝ => (a ^ 2 * τ * u) * exp (-(a ^ 2 * τ * u))) =
      fun τ => (a ^ 2 * u) * (τ * exp (-τ * (a ^ 2 * u))) := by
    funext τ
    rw [show -(a ^ 2 * τ * u) = -τ * (a ^ 2 * u) by ring]
    ring
  rw [he, integral_const_mul]
  ring

/-- The exact sharp 2/e bound in eq:Ward-CM-derivative. -/
theorem wardLaplaceKernel_scaled_derivative_bound (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    -u * deriv (wardLaplaceKernel ρ a) u ≤ (2 / exp 1) * wardLaplaceKernel ρ a (u / 2) := by
  rw [wardLaplaceKernel_scaled_derivative ρ hp ha hu, wardLaplaceKernel_eq ρ a (half_pos hu).le]
  have hgi : Integrable (fun τ : ℝ => (a ^ 2 * τ * u) * exp (-(a ^ 2 * τ * u))) ρ := by
    have hi := (nonnegative_laplace_first_moment_integrable ρ hp
      (mul_pos (sq_pos_of_pos ha) hu)).const_mul (a ^ 2 * u)
    apply hi.congr
    filter_upwards with τ
    rw [show -(a ^ 2 * τ * u) = -τ * (a ^ 2 * u) by ring]
    ring
  have hd := (nonnegative_laplace_integrable ρ hp
    (mul_nonneg (sq_nonneg a) (half_pos hu).le)).const_mul (2 / exp 1)
  calc
    _ ≤ ∫ τ : ℝ, (2 / exp 1) * exp (-τ * (a ^ 2 * (u / 2))) ∂ρ := by
      apply integral_mono_ae hgi hd
      filter_upwards with τ
      convert ward_sharp_exp_half_bound (a ^ 2 * τ * u) using 1
      congr 2
      ring
    _ = _ := integral_const_mul _ _

end UV
