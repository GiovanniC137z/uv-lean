import UV.WardCubicRemainder
import UV.WardMomentumDerivative

/-! The literal momentum-integral form of the cubic Ward remainder. -/
noncomputable section
open MeasureTheory Filter Set Metric Real Asymptotics
open scoped Topology BigOperators

namespace UV

theorem ward_laplace_smallQ_cubic_integral
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ)
    {a : ℝ} (ha : 0 < a) {m : ℝ} (hm : 0 ≤ m) (e : ℝ) (ν : Fin 4)
    (hi : IntegrableOn (fun u => wardLaplaceKernel ρ a u ^ 2) (Ioi 0))
    (hC3 : ContDiff ℝ 3 (fun k : DiracMomentum => wardLaplaceKernel ρ a (‖k‖ ^ 2)))
    {r : ℝ} (hr : 0 < r) {B : DiracMomentum → ℝ} (hBi : Integrable B)
    (hB : ∀ᵐ k ∂volume, ∀ P ∈ closedBall (0 : DiracMomentum) r,
      ‖iteratedFDeriv ℝ 3 (wardWeightedRealShift (wardLaplaceKernel ρ a) m ν k) P‖ ≤ B k) :
    (fun Q : DiracMomentum =>
      (∑ μ, (Q μ : ℂ) * bareWardPolarization (wardLaplaceKernel ρ a) m e Q μ ν) -
        (((-4 * e ^ 2 * (2 * π) ^ (-4 : ℤ) * ∫ k : DiracMomentum,
          ‖k‖ ^ 2 * wardLaplaceKernel ρ a (‖k‖ ^ 2) *
            deriv (wardLaplaceKernel ρ a) (‖k‖ ^ 2) / (‖k‖ ^ 2 + m ^ 2) : ℝ) : ℂ) * (Q ν : ℂ)))
      =O[𝓝 0] (fun Q => ‖Q‖ ^ 3) := by
  simpa only [qedKappa_laplace_momentum_derivative ρ hp ha m e hi] using
    ward_laplace_smallQ_cubic ρ hp ha hm e ν hi hC3 hr hBi hB

end UV
