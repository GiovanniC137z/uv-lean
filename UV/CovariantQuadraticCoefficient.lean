import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.NormNum

/-! The quadratic part of a covariant kernel contraction without any
commutativity assumption on its coefficients. Thus the kernel can itself
take values in an operator ring: the left curvature, kernel and right
curvature retain their source order. -/

noncomputable section

namespace UV

theorem covariant_H_ordered_quadratic_coefficient
    {A : Type*} [Semiring A] (F H G : PowerSeries A)
    (hF : PowerSeries.coeff 0 F = 0) (hG : PowerSeries.coeff 0 G = 0) :
    PowerSeries.coeff 2 (F * H * G) =
      PowerSeries.coeff 1 F * PowerSeries.coeff 0 H * PowerSeries.coeff 1 G := by
  simp only [PowerSeries.coeff_mul]
  norm_num [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, hF, hG]

theorem covariant_H_quadratic_independent_of_higher_coefficients
    {A : Type*} [Semiring A] (F H H' G : PowerSeries A)
    (hF : PowerSeries.coeff 0 F = 0) (hG : PowerSeries.coeff 0 G = 0)
    (hH : PowerSeries.coeff 0 H = PowerSeries.coeff 0 H') :
    PowerSeries.coeff 2 (F * H * G) = PowerSeries.coeff 2 (F * H' * G) := by
  rw [covariant_H_ordered_quadratic_coefficient F H G hF hG,
    covariant_H_ordered_quadratic_coefficient F H' G hF hG, hH]

end UV
