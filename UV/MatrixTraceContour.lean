import UV.MatrixJacobi
import UV.DiskRootFamily

/-! The trace versions of the actual determinant argument principle and first
root moment. A numerical root count is certified only with a proved complex
quadrature-error bound. -/

noncomputable section
open Set Metric MeromorphicOn
open scoped Complex Matrix.Norms.Elementwise

namespace UV

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem matrix_diskRootMoment_trace {K : ℂ → Matrix n n ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hK : ∀ z ∈ sphere c r, DifferentiableAt ℂ K z) :
    diskRootMoment (fun z => (K z).det) c r =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        (∮ z in C(c, r), z * ((K z)⁻¹ * deriv K z).trace) := by
  unfold diskRootMoment
  congr 1
  apply circleIntegral.integral_congr hr
  intro z hz
  dsimp only
  rw [logDeriv_apply, matrix_jacobi_logDeriv (hK z hz)]

theorem matrix_disk_argument_principle {K : ℂ → Matrix n n ℂ} {c : ℂ} {r : ℝ}
    (hK : AnalyticOnNhd ℂ K (closedBall c r)) (hr : 0 < r)
    (hb : ∀ z ∈ sphere c r, (K z).det ≠ 0) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        (∮ z in C(c, r), ((K z)⁻¹ * deriv K z).trace) =
      (diskZeroCount (fun z => (K z).det) c r : ℂ) := by
  rw [← disk_argument_principle (matrix_det_analyticOnNhd hK) hr hb]
  congr 1
  apply circleIntegral.integral_congr hr.le
  intro z hz
  exact (matrix_jacobi_logDeriv (hK z (sphere_subset_closedBall hz)).differentiableAt).symm

theorem matrix_diskZeroCount_nonneg {K : ℂ → Matrix n n ℂ} {c : ℂ} {r : ℝ}
    (hK : AnalyticOnNhd ℂ K (closedBall c r)) :
    0 ≤ diskZeroCount (fun z => (K z).det) c r := by
  exact finsum_nonneg (matrix_det_analyticOnNhd hK).divisor_nonneg

theorem matrix_unique_root_trace_moment {K : ℂ → Matrix n n ℂ} {c z₀ : ℂ} {r : ℝ}
    (hK : AnalyticOnNhd ℂ K (closedBall c r)) (hr : 0 < r)
    (hb : ∀ z ∈ sphere c r, (K z).det ≠ 0)
    (hcount : diskZeroCount (fun z => (K z).det) c r = 1)
    (hz : z₀ ∈ ball c r) (hzero : (K z₀).det = 0) :
    z₀ = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      (∮ z in C(c, r), z * ((K z)⁻¹ * deriv K z).trace) := by
  rw [← matrix_diskRootMoment_trace hr.le
    (fun z hz => (hK z (sphere_subset_closedBall hz)).differentiableAt)]
  exact (diskRootMoment_eq_of_count_one (matrix_det_analyticOnNhd hK) hr hb hcount hz hzero).symm

theorem certified_integer_count_one {N : ℤ} {approximation : ℂ} {ε : ℝ}
    (herror : ‖(N : ℂ) - approximation‖ ≤ ε)
    (hmargin : ‖approximation - 1‖ + ε < 1 / 2) : N = 1 := by
  have htri : ‖(N : ℂ) - 1‖ ≤ ε + ‖approximation - 1‖ :=
    (norm_sub_le_norm_sub_add_norm_sub (N : ℂ) approximation 1).trans
      (add_le_add_right herror _)
  have habs : |(N : ℝ) - 1| ≤ ‖(N : ℂ) - 1‖ := by
    simpa using Complex.abs_re_le_norm ((N : ℂ) - 1)
  have hsmall : |(N : ℝ) - 1| < 1 := by linarith
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hsmall
  have hlo' : (0 : ℝ) < N := by linarith
  have hhi' : (N : ℝ) < 2 := by linarith
  have hloN : (0 : ℤ) < N := by exact_mod_cast hlo'
  have hhiN : N < (2 : ℤ) := by exact_mod_cast hhi'
  omega

theorem matrix_disk_count_one_of_certified_quadrature
    {K : ℂ → Matrix n n ℂ} {c approximation : ℂ} {r ε : ℝ}
    (hK : AnalyticOnNhd ℂ K (closedBall c r)) (hr : 0 < r)
    (hb : ∀ z ∈ sphere c r, (K z).det ≠ 0)
    (herror : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ *
      (∮ z in C(c, r), ((K z)⁻¹ * deriv K z).trace) - approximation‖ ≤ ε)
    (hmargin : ‖approximation - 1‖ + ε < 1 / 2) :
    diskZeroCount (fun z => (K z).det) c r = 1 := by
  rw [matrix_disk_argument_principle hK hr hb] at herror
  exact certified_integer_count_one herror hmargin

end UV
