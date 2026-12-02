import UV.BackgroundKernelCovariance
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring

/-! The flat quadratic part of the full covariant H action.  The curvature
contraction gives the transverse symbol, and the reciprocal scalar kernel
gives its inverse on the transverse subspace.  A formal coefficient lemma
shows why positive-degree variations of H cannot enter this quadratic term.
No estimate on higher interaction vertices is inferred. -/

noncomputable section
open scoped BigOperators

namespace UV

variable {I R : Type*} [Fintype I] [CommRing R]

def flatGaugeDot (a b : I → R) : R := ∑ i, a i * b i

def flatGaugeCurvature (p a : I → R) (i j : I) : R := p i * a j - p j * a i

theorem flat_gauge_dot_comm (a b : I → R) : flatGaugeDot a b = flatGaugeDot b a := by
  simp only [flatGaugeDot, mul_comm]

theorem flat_gauge_curvature_contraction (p a b : I → R) :
    (∑ i, ∑ j, flatGaugeCurvature p a i j * flatGaugeCurvature p b i j) =
      2 * (flatGaugeDot p p * flatGaugeDot a b - flatGaugeDot p a * flatGaugeDot p b) := by
  have he (i j : I) : flatGaugeCurvature p a i j * flatGaugeCurvature p b i j =
      (p i * p i) * (a j * b j) - (p i * a i) * (p j * b j) -
        (p i * b i) * (p j * a j) + (a i * b i) * (p j * p j) := by
    dsimp only [flatGaugeCurvature]
    ring
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [← Fintype.sum_mul_sum, flatGaugeDot]
  ring

def flatGaugeSymbol (p : I → R) (h : R) (a : I → R) : I → R :=
  fun i => h * (flatGaugeDot p p * a i - p i * flatGaugeDot p a)

theorem flat_gauge_symbol_bilinear (p a b : I → R) (h : R) :
    flatGaugeDot a (flatGaugeSymbol p h b) =
      h * (flatGaugeDot p p * flatGaugeDot a b - flatGaugeDot p a * flatGaugeDot p b) := by
  have he (i : I) : a i * flatGaugeSymbol p h b i =
      h * flatGaugeDot p p * (a i * b i) - h * flatGaugeDot p b * (p i * a i) := by
    dsimp only [flatGaugeSymbol]
    ring
  simp only [flatGaugeDot, he, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem flat_H_action_quadratic (p a : I → ℝ) (h : ℝ) :
    (1 / 4 : ℝ) * h * (∑ i, ∑ j, flatGaugeCurvature p a i j ^ 2) =
      (1 / 2 : ℝ) * flatGaugeDot a (flatGaugeSymbol p h a) := by
  simp_rw [pow_two]
  rw [flat_gauge_curvature_contraction, flat_gauge_symbol_bilinear]
  ring

section Field

variable {K : Type*} [Field K]

def flatTransverseProjector (p a : I → K) : I → K :=
  fun i => a i - p i * flatGaugeDot p a / flatGaugeDot p p

theorem flat_transverse_projector_orthogonal (p a : I → K)
    (hp : flatGaugeDot p p ≠ 0) :
    flatGaugeDot p (flatTransverseProjector p a) = 0 := by
  have he (i : I) : p i * flatTransverseProjector p a i =
      p i * a i - (p i * p i) * flatGaugeDot p a / flatGaugeDot p p := by
    dsimp only [flatTransverseProjector]
    ring
  simp only [flatGaugeDot, he, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul]
  change flatGaugeDot p a - flatGaugeDot p p * flatGaugeDot p a / flatGaugeDot p p = 0
  rw [mul_div_cancel_left₀ _ hp, sub_self]

theorem flat_transverse_projector_on_transverse (p a : I → K)
    (ha : flatGaugeDot p a = 0) : flatTransverseProjector p a = a := by
  ext i
  simp [flatTransverseProjector, ha]

theorem flat_transverse_projector_idempotent (p a : I → K)
    (hp : flatGaugeDot p p ≠ 0) :
    flatTransverseProjector p (flatTransverseProjector p a) = flatTransverseProjector p a :=
  flat_transverse_projector_on_transverse p _ (flat_transverse_projector_orthogonal p a hp)

theorem flat_transverse_projector_scalar (p a : I → K) (c : K) :
    flatTransverseProjector p (fun i => c * a i) =
      fun i => c * flatTransverseProjector p a i := by
  have hd : flatGaugeDot p (fun i => c * a i) = c * flatGaugeDot p a := by
    simp only [flatGaugeDot, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  ext i
  rw [flatTransverseProjector, hd, flatTransverseProjector]
  ring

theorem flat_gauge_symbol_projector (p a : I → K) (h : K)
    (hp : flatGaugeDot p p ≠ 0) :
    flatGaugeSymbol p h a = fun i => flatGaugeDot p p * h * flatTransverseProjector p a i := by
  ext i
  dsimp only [flatGaugeSymbol, flatTransverseProjector]
  field_simp

/-- The declared covariance Φ P_T/p² is the two-sided inverse of the
transverse quadratic operator, with zero momentum explicitly excluded. -/
theorem flat_H_covariance_two_sided (p a : I → K) (h Φ : K)
    (hp : flatGaugeDot p p ≠ 0) (hΦ : h * Φ = 1) :
    flatGaugeSymbol p h (fun i => Φ / flatGaugeDot p p * flatTransverseProjector p a i) =
        flatTransverseProjector p a ∧
    (fun i => Φ / flatGaugeDot p p * flatTransverseProjector p (flatGaugeSymbol p h a) i) =
        flatTransverseProjector p a := by
  have hc : flatGaugeDot p p * h * (Φ / flatGaugeDot p p) = 1 := by
    calc
      flatGaugeDot p p * h * (Φ / flatGaugeDot p p) =
          (h * Φ) * (flatGaugeDot p p / flatGaugeDot p p) := by ring
      _ = 1 := by rw [hΦ, div_self hp, mul_one]
  constructor
  · rw [flat_gauge_symbol_projector _ _ _ hp, flat_transverse_projector_scalar,
      flat_transverse_projector_idempotent _ _ hp]
    ext i
    dsimp only
    rw [← mul_assoc, hc, one_mul]
  · rw [flat_gauge_symbol_projector _ _ _ hp, flat_transverse_projector_scalar,
      flat_transverse_projector_idempotent _ _ hp]
    ext i
    dsimp only
    calc
      Φ / flatGaugeDot p p * (flatGaugeDot p p * h * flatTransverseProjector p a i) =
          (flatGaugeDot p p * h * (Φ / flatGaugeDot p p)) * flatTransverseProjector p a i := by ring
      _ = _ := by rw [hc, one_mul]

end Field

/-- F(0)=0 forces both curvature factors in the second-order term to be
linear, and the kernel factor to have order zero. -/
theorem covariant_H_quadratic_coefficient (F H : PowerSeries R)
    (hF : PowerSeries.coeff 0 F = 0) :
    PowerSeries.coeff 2 (F * H * F) =
      PowerSeries.coeff 0 H * (PowerSeries.coeff 1 F) ^ 2 := by
  simp only [PowerSeries.coeff_mul]
  norm_num [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, hF]
  ring

end UV
