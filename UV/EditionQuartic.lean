import UV.ContinueCurvatureGaussian
import UV.NeutralTipChargeTaylor

/-! The one-dimensional quartic comparison after the finite-coupling
corollary. The right derivatives of the exact integral yield a power series
that diverges at every nonzero real argument. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped NNReal Topology

namespace UV.EditionQuartic

private theorem standard : sourceGaussian 1 = gaussianReal 0 1 := by
  rw [sourceGaussian, ContinueCurvatureGaussian.sourceGaussianBase_eq_gaussianReal,
    gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  norm_num

private def moment (j : ℕ) : ℝ := ∫ x : ℝ, x^(2*j) ∂gaussianReal 0 1

private theorem scale (j : ℕ) :
    moment j = 2^j * (2 * gaussianEvenMoment 0 j / sqrt π) := by
  rw [moment, ← standard, sourceGaussian, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, sourceGaussianBase_even_moment]
  rw [pow_mul, mul_one, sq_sqrt (by norm_num)]

private theorem rec_moment (j : ℕ) :
    moment (j+1) = (2*(j:ℝ)+1) * moment j := by
  rw [scale, scale, centered_gaussian_half_recurrence, pow_succ]
  ring

theorem gaussian_even (j : ℕ) :
    (∫ x : ℝ, x^(2*j) ∂gaussianReal 0 1) =
      ((2*j).factorial : ℝ) / (2^j * j.factorial) := by
  change moment j = _
  induction j with
  | zero => simp [moment]
  | succ j ih =>
    have hn : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    rw [rec_moment, ih, Nat.mul_succ, Nat.factorial_succ, Nat.factorial_succ (2*j),
      Nat.factorial_succ j, pow_succ]
    push_cast
    field_simp
    ring

def Z (g : ℝ) : ℝ := ∫ x : ℝ, exp (-(g*x^4)) ∂gaussianReal 0 1

def coefficient (n : ℕ) := iteratedDerivWithin n Z (Ici 0) 0 / (n.factorial : ℝ)

private theorem integrable (n : ℕ) :
    Integrable (fun x : ℝ => (x^4)^n) (gaussianReal 0 1) := by
  simp_rw [← pow_mul, ← standard]
  exact sourceGaussian_power_integrable _ _

private theorem jet (n : ℕ) : iteratedDerivWithin n Z (Ici 0) 0 = (-1:ℝ)^n * moment (2*n) := by
  have h := NeutralTipCharge.laplace_charge_jet_of_finite_moments
    (gaussianReal 0 1) (A := fun x => x^4) (by fun_prop) (fun x => by positivity)
    (fun j _ => integrable j) n le_rfl
  simpa only [Z, moment, ← pow_mul, ← mul_assoc, show 2*2 = (4:ℕ) by decide] using h

theorem coefficient_formula (n : ℕ) :
    coefficient n = (-1:ℝ)^n * (4*n).factorial / (2^(2*n) * (2*n).factorial * n.factorial) := by
  rw [coefficient, jet, moment, gaussian_even, show 2*(2*n) = 4*n by omega]
  ring

private theorem coefficient_ne (n : ℕ) : coefficient n ≠ 0 := by
  rw [coefficient_formula]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (by exact_mod_cast Nat.factorial_ne_zero _)) (by positivity)

theorem ratio (n : ℕ) :
    |coefficient (n+1) / coefficient n| = (4*(n:ℝ)+1)*(4*n+3)/(n+1) := by
  have h : coefficient (n+1) =
      -((4*(n:ℝ)+1)*(4*n+3)/(n+1)) * coefficient n := by
    rw [coefficient, coefficient, jet, jet, Nat.mul_succ, rec_moment (2*n+1),
      rec_moment (2*n), pow_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [h, mul_div_cancel_right₀ _ (coefficient_ne n), abs_neg, abs_of_nonneg (by positivity)]

theorem partition_bounds {g : ℝ} (hg : 0 ≤ g) : 0 < Z g ∧ Z g ≤ 1 := by
  let f := fun x : ℝ => exp (-(g*x^4))
  have h (x) : f x ≤ 1 := exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))
  have hi : Integrable f (gaussianReal 0 1) :=
    (integrable_const (1:ℝ)).mono' (by unfold f; fun_prop) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (show 0 < f x from exp_pos _)]
      exact h x)
  constructor
  · refine (integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) hi).mpr ?_
    have full : Function.support f = univ := by ext; simp [f, exp_ne_zero]
    rw [full, measure_univ]
    exact zero_lt_one
  · simpa [Z, f] using
      integral_mono hi (integrable_const (1:ℝ)) (fun x => h x)

theorem radius_zero {g : ℝ} (hg : g ≠ 0) :
    ¬Summable (fun n : ℕ => coefficient n * g^n) := by
  have pos := abs_pos.mpr hg
  refine not_summable_of_ratio_norm_eventually_ge (r := 2) (by norm_num)
    (Eventually.frequently (Eventually.of_forall fun n =>
      norm_ne_zero_iff.mpr (mul_ne_zero (coefficient_ne _) (pow_ne_zero _ hg)))) ?_
  obtain ⟨N,hN⟩ := exists_nat_gt (2/|g|)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h : 2 ≤ (n:ℝ) * |g| := (div_le_iff₀ pos).mp
    (hN.le.trans (by exact_mod_cast hn))
  have j : (n:ℝ) ≤ (4*(n:ℝ)+1)*(4*n+3)/(n+1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  have bound := h.trans (mul_le_mul_of_nonneg_right j pos.le)
  have hratio := ratio n
  rw [abs_div, div_eq_iff (abs_ne_zero.mpr (coefficient_ne n))] at hratio
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, hratio, pow_succ, abs_mul]
  convert mul_le_mul_of_nonneg_right bound (mul_nonneg (abs_nonneg (coefficient n))
    (abs_nonneg (g^n))) using 1
  ring

open private weightedMark weighted_laplace_derivative from UV.NeutralTipChargeTaylor

/-- Genuine derivatives within the physical half-line, including the endpoint. -/
theorem right_derivative (n : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    HasDerivWithinAt (iteratedDerivWithin n Z (Ici 0))
      (iteratedDerivWithin (n+1) Z (Ici 0) g) (Ici 0) g := by
  let L (j : ℕ) (s : ℝ) := ∫ x : ℝ, weightedMark (x^4) j s ∂gaussianReal 0 1
  have h (j : ℕ) (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt (L j) (L (j+1) s) (Ici 0) s :=
    weighted_laplace_derivative (gaussianReal 0 1) (A := fun x => x^4)
      (by fun_prop) (fun _ => by positivity) j (integrable j) (integrable (j+1)) hs
  have eq (j : ℕ) : EqOn (iteratedDerivWithin j Z (Ici 0)) (L j) (Ici 0) := by
    induction j with
    | zero => intro s _; simp [Z, L, weightedMark]
    | succ j ih =>
      intro s hs
      rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih hs)]
      exact (h j s hs).derivWithin (uniqueDiffOn_Ici _ s hs)
  rw [eq (n+1) hg]
  exact (h n g hg).congr (eq n) (eq n hg)

end UV.EditionQuartic
