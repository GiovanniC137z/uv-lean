import UV.WardLinearCoefficient
import UV.GaussianWardCoefficient

/-! The four-dimensional derivative-integral normalization in the Ward
small-transfer and Gaussian coefficient displays. -/
noncomputable section
open MeasureTheory Set Real

namespace UV

theorem radial_derivative_coefficient_fourier (F : ℝ → ℝ) (m : ℝ) :
    (2 * π) ^ (-4 : ℤ) * (∫ k : DiracMomentum,
      ‖k‖ ^ 2 * F (‖k‖ ^ 2) * deriv F (‖k‖ ^ 2) / (‖k‖ ^ 2 + m ^ 2)) =
      (16 * π ^ 2)⁻¹ * ∫ u in Ioi 0, u ^ 2 * F u * deriv F u / (u + m ^ 2) := by
  have h := radial_second_weight_fourier (fun u => F u * deriv F u / (u + m ^ 2))
  convert h using 1 <;>
    congr 1 <;> apply integral_congr_ae <;> filter_upwards with x <;> ring

theorem qedKappa_laplace_momentum_derivative
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ)
    {a : ℝ} (ha : 0 < a) (m e : ℝ)
    (hi : IntegrableOn (fun u => wardLaplaceKernel ρ a u ^ 2) (Ioi 0)) :
    qedKappa (wardLaplaceKernel ρ a) m e =
      -4 * e ^ 2 * (2 * π) ^ (-4 : ℤ) * ∫ k : DiracMomentum,
        ‖k‖ ^ 2 * wardLaplaceKernel ρ a (‖k‖ ^ 2) *
          deriv (wardLaplaceKernel ρ a) (‖k‖ ^ 2) / (‖k‖ ^ 2 + m ^ 2) := by
  rw [qedKappa_laplace_derivative_formula ρ hp ha m e hi]
  calc
    _ = (-4 * e ^ 2) * ((16 * π ^ 2)⁻¹ * ∫ u in Ioi 0,
      u ^ 2 * wardLaplaceKernel ρ a u * deriv (wardLaplaceKernel ρ a) u / (u + m ^ 2)) := by ring
    _ = _ := by rw [← radial_derivative_coefficient_fourier]; ring

theorem gaussian_Ward_coefficient_momentum {t : ℝ} (ht : 0 < t) (m e : ℝ) :
    qedKappa (wardGaussianProfile t) m e =
      -4 * e ^ 2 * (2 * π) ^ (-4 : ℤ) * ∫ k : DiracMomentum,
        ‖k‖ ^ 2 * wardGaussianProfile t (‖k‖ ^ 2) *
          deriv (wardGaussianProfile t) (‖k‖ ^ 2) / (‖k‖ ^ 2 + m ^ 2) := by
  have hs : (∫ u in Ioi 0, u ^ 2 * wardGaussianProfile t u *
      deriv (wardGaussianProfile t) u / (u + m ^ 2)) =
      -t * ∫ u in Ioi 0, u ^ 2 * exp (-(2 * t) * u) / (u + m ^ 2) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    rw [(wardGaussianProfile_hasDerivAt t u).deriv, ← wardGaussianProfile_square]
    ring
  rw [wardGaussianProfile_kappa_radial ht m e]
  calc
    _ = (-4 * e ^ 2) * ((16 * π ^ 2)⁻¹ * ∫ u in Ioi 0,
      u ^ 2 * wardGaussianProfile t u * deriv (wardGaussianProfile t) u / (u + m ^ 2)) := by
      rw [hs]
      ring
    _ = _ := by rw [← radial_derivative_coefficient_fourier]; ring

end UV
