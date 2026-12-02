import UV.GaussianWardMajorant
import UV.WardRayCubicRemainder
import UV.WardMomentumDerivative

/-! The unconditional Gaussian cubic Ward violation, with the complete
weighted derivative bound proved explicitly and the original tensor retained. -/
noncomputable section
open MeasureTheory Filter Set Metric Real Asymptotics
open scoped Topology BigOperators

namespace UV

theorem gaussian_Ward_polarization_eq_dirac (t m e : ℝ) (Q : DiracMomentum) (μ ν : Fin 4) :
    bareWardPolarization (wardGaussianProfile t) m e Q μ ν =
      bareWardPolarization (wardLaplaceKernel (Measure.dirac t) 1) m e Q μ ν := by
  unfold bareWardPolarization
  congr 1
  apply integral_congr_ae
  filter_upwards with k
  unfold bareWardTensor
  rw [wardLaplaceKernel_dirac_nonnegative t (sq_nonneg _),
    wardLaplaceKernel_dirac_nonnegative t (sq_nonneg _)]

theorem gaussian_Ward_kappa_eq_dirac (t m e : ℝ) :
    qedKappa (wardGaussianProfile t) m e =
      qedKappa (wardLaplaceKernel (Measure.dirac t) 1) m e := by
  unfold qedKappa
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [wardLaplaceKernel_dirac_nonnegative t hu.le]

theorem gaussian_Ward_smallQ_cubic {t m : ℝ} (ht : 0 < t) (hm : 0 < m)
    (e : ℝ) (ν : Fin 4) :
    (fun Q : DiracMomentum =>
      (∑ μ, (Q μ : ℂ) * bareWardPolarization (wardGaussianProfile t) m e Q μ ν) -
        (qedKappa (wardGaussianProfile t) m e : ℂ) * (Q ν : ℂ)) =O[𝓝 0]
      (fun Q => ‖Q‖ ^ 3) := by
  have hp : ∀ᵐ τ ∂Measure.dirac t, 0 ≤ τ := by simpa using ht.le
  have hi : IntegrableOn (fun u => wardLaplaceKernel (Measure.dirac t) 1 u ^ 2) (Ioi 0) :=
    (wardGaussianProfile_square_integrable ht).congr_fun
      (fun u hu => by rw [wardLaplaceKernel_dirac_nonnegative t hu.le]) measurableSet_Ioi
  have hC3 : ContDiff ℝ 3 (fun k : DiracMomentum =>
      wardLaplaceKernel (Measure.dirac t) 1 (‖k‖ ^ 2)) := by
    have he : (fun k : DiracMomentum => wardLaplaceKernel (Measure.dirac t) 1 (‖k‖ ^ 2)) =
        fun k => exp (-t * ‖k‖ ^ 2) := by
      funext k
      exact wardLaplaceKernel_dirac_nonnegative t (sq_nonneg _)
    rw [he]
    exact Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hweighted (k : DiracMomentum) :
      wardWeightedRealShift (wardLaplaceKernel (Measure.dirac t) 1) m ν k =
        wardWeightedRealShift (wardGaussianProfile t) m ν k := by
    funext P
    unfold wardWeightedRealShift
    rw [wardLaplaceKernel_dirac_nonnegative t (sq_nonneg _),
      wardLaplaceKernel_dirac_nonnegative t (sq_nonneg _)]
  have hB : ∀ᵐ k ∂volume, ∀ P ∈ closedBall (0 : DiracMomentum) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedDeriv 3 (fun y : ℝ =>
        wardWeightedRealShift (wardLaplaceKernel (Measure.dirac t) 1) m ν k (y • P)) s‖ ≤
          gaussianWardCubicMajorant t m k * ‖P‖ ^ 3 := by
    filter_upwards with k
    intro P hP s hs
    rw [hweighted]
    exact gaussian_ward_third_ray_bound ht hm ν k P
      (by simpa only [mem_closedBall, dist_zero_right] using hP) hs
  have h := ward_laplace_ray_smallQ_cubic (Measure.dirac t) hp (by norm_num) hm.le e ν hi hC3
    (by norm_num : (0 : ℝ) < 1) (gaussianWardCubicMajorant_integrable ht m) hB
  apply h.congr_left
  intro Q
  simp_rw [← gaussian_Ward_polarization_eq_dirac, ← gaussian_Ward_kappa_eq_dirac]

/-- Both identities in eq:gaussian-Ward-violation, together with the
strict positivity of the actual coefficient for nonzero charge. -/
theorem gaussian_Ward_violation {t m e : ℝ} (ht : 0 < t) (hm : 0 < m) (he : e ≠ 0) (ν : Fin 4) :
    0 < qedKappa (wardGaussianProfile t) m e ∧
    ((fun Q : DiracMomentum =>
      (∑ μ, (Q μ : ℂ) * bareWardPolarization (wardGaussianProfile t) m e Q μ ν) -
        (qedKappa (wardGaussianProfile t) m e : ℂ) * (Q ν : ℂ)) =O[𝓝 0]
      (fun Q => ‖Q‖ ^ 3)) ∧
    ∀ μ, bareWardPolarization (wardGaussianProfile t) m e 0 μ ν =
      (qedKappa (wardGaussianProfile t) m e : ℂ) * (if μ = ν then 1 else 0) :=
  ⟨gaussian_Ward_coefficient_pos ht m he, gaussian_Ward_smallQ_cubic ht hm e ν,
    fun μ => gaussian_Ward_zero_tensor ht m e μ ν⟩

end UV
