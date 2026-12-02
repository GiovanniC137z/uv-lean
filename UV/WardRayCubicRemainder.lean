import UV.WardLinearCoefficient
import UV.CubicRayTaylor
import UV.MasslessWardCommonCutoff

/-! The directional third-derivative form of the actual small-transfer Ward
theorem, used to verify the Gaussian instance from explicit ray derivatives. -/
noncomputable section
open MeasureTheory Filter Set Metric Real Asymptotics
open scoped Topology BigOperators

namespace UV

theorem ward_laplace_ray_cubic_remainder_bound
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ)
    {a : ℝ} (ha : 0 < a) {m : ℝ} (hm : 0 ≤ m) (e : ℝ) (ν : Fin 4)
    (hi : IntegrableOn (fun u => wardLaplaceKernel ρ a u ^ 2) (Ioi 0))
    (hC3 : ContDiff ℝ 3 (fun k : DiracMomentum => wardLaplaceKernel ρ a (‖k‖ ^ 2)))
    {r : ℝ} {B : DiracMomentum → ℝ} (hBi : Integrable B)
    (hB : ∀ᵐ k ∂volume, ∀ P ∈ closedBall (0 : DiracMomentum) r,
      ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedDeriv 3 (fun y : ℝ => wardWeightedRealShift (wardLaplaceKernel ρ a) m ν k (y • P)) s‖ ≤ B k * ‖P‖ ^ 3)
    {Q : DiracMomentum} (hQ : ‖Q‖ ≤ r) :
    ‖(∑ μ, (Q μ : ℂ) * bareWardPolarization (wardLaplaceKernel ρ a) m e Q μ ν) -
      (qedKappa (wardLaplaceKernel ρ a) m e : ℂ) * (Q ν : ℂ)‖ ≤
      (‖((-(e ^ 2) * (2 * π) ^ (-4 : ℤ) : ℝ) : ℂ)‖ * ∫ k, B k) * ‖Q‖ ^ 3 := by
  let F := wardLaplaceKernel ρ a
  let c := -(e ^ 2) * (2 * π) ^ (-4 : ℤ)
  have hF : Measurable F := (wardLaplaceKernel_continuous ρ hp a).measurable
  have hH (μ j : Fin 4) : Integrable (bareWardTensor F m Q μ j) :=
    bareWardTensor_integrable_of_square hF hi m Q μ j
  have hR := (ward_common_cutoff_nonnegative_mass ρ hp a hm Q hH).1 ν
  have hL := (wardLinearRealTerm_laplace_integral ρ hp ha m hi ν Q).1
  change Integrable (bareWardRemainder F m Q ν) at hR
  have hLC : Integrable (fun k => (wardLinearRealTerm F m ν Q k : ℂ)) := hL.ofReal
  have herr : Integrable (fun k => bareWardRemainder F m Q ν k -
      (wardLinearRealTerm F m ν Q k : ℂ)) := hR.sub hL.ofReal
  have hpoint : ∀ᵐ k ∂volume, ‖bareWardRemainder F m Q ν k -
      (wardLinearRealTerm F m ν Q k : ℂ)‖ ≤ B k * ‖Q‖ ^ 3 := by
    filter_upwards [hB, (Set.countable_singleton (0 : DiracMomentum)).ae_notMem volume]
      with k hk hk0
    have hkn : 0 < ‖k‖ := norm_pos_iff.mpr (by simpa only [mem_singleton_iff] using hk0)
    have hd := (wardLaplaceKernel_hasDerivAt ρ hp ha (sq_pos_of_pos hkn)).differentiableAt.hasDerivAt
    have hb := norm_cubic_odd_taylor_remainder_of_ray_bound (wardWeightedRealShift_contDiff hC3 m ν k) hk hQ
    rw [wardWeightedRealShift_linear_derivative hd m ν Q] at hb
    rw [← wardWeightedRealShift_odd_eq_remainder, ← Complex.ofReal_sub, Complex.norm_real]
    exact hb
  have hbound := norm_integral_le_of_norm_le (hBi.mul_const (‖Q‖ ^ 3)) hpoint
  rw [integral_mul_const] at hbound
  have hlin : (c : ℂ) * (∫ k, (wardLinearRealTerm F m ν Q k : ℂ)) =
      (qedKappa F m e : ℂ) * (Q ν : ℂ) := by
    rw [integral_complex_ofReal, ← Complex.ofReal_mul,
      wardLinearRealTerm_laplace_normalized ρ hp ha m e hi ν Q, Complex.ofReal_mul]
  rw [ward_common_cutoff_polarization_nonnegative_mass ρ hp a hm e Q hH ν, ← hlin]
  change ‖(c : ℂ) * (∫ k, bareWardRemainder F m Q ν k) -
    (c : ℂ) * (∫ k, (wardLinearRealTerm F m ν Q k : ℂ))‖ ≤ _
  rw [← mul_sub, ← integral_sub hR hLC, norm_mul]
  have hb := mul_le_mul_of_nonneg_left hbound (norm_nonneg (c : ℂ))
  simpa only [mul_assoc] using hb

/-- The source's O(|Q|^3) remainder, with the original canonical tensor,
under actual C3 radial smoothness and a common L1 weighted derivative bound. -/
theorem ward_laplace_ray_smallQ_cubic
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ)
    {a : ℝ} (ha : 0 < a) {m : ℝ} (hm : 0 ≤ m) (e : ℝ) (ν : Fin 4)
    (hi : IntegrableOn (fun u => wardLaplaceKernel ρ a u ^ 2) (Ioi 0))
    (hC3 : ContDiff ℝ 3 (fun k : DiracMomentum => wardLaplaceKernel ρ a (‖k‖ ^ 2)))
    {r : ℝ} (hr : 0 < r) {B : DiracMomentum → ℝ} (hBi : Integrable B)
    (hB : ∀ᵐ k ∂volume, ∀ P ∈ closedBall (0 : DiracMomentum) r,
      ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedDeriv 3 (fun y : ℝ => wardWeightedRealShift (wardLaplaceKernel ρ a) m ν k (y • P)) s‖ ≤ B k * ‖P‖ ^ 3) :
    (fun Q : DiracMomentum =>
      (∑ μ, (Q μ : ℂ) * bareWardPolarization (wardLaplaceKernel ρ a) m e Q μ ν) -
        (qedKappa (wardLaplaceKernel ρ a) m e : ℂ) * (Q ν : ℂ)) =O[𝓝 0]
      (fun Q => ‖Q‖ ^ 3) := by
  apply IsBigO.of_bound (‖((-(e ^ 2) * (2 * π) ^ (-4 : ℤ) : ℝ) : ℂ)‖ * ∫ k, B k)
  filter_upwards [closedBall_mem_nhds (0 : DiracMomentum) hr] with Q hQ
  have hqn : ‖Q‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hQ
  simpa only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg Q) 3)] using
    ward_laplace_ray_cubic_remainder_bound ρ hp ha hm e ν hi hC3 hBi hB hqn

end UV
