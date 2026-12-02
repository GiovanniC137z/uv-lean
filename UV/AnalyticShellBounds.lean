import UV.LocalPlemeljMultipliers
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.RealDeriv

/-! A holomorphic numerator and its derivative have genuine O(epsilon)
uniform differences on a compact shell chart. No boundary convergence is
supplied as a premise. -/

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology
namespace UV

def shellComplexPoint (c η ε x : ℝ) : ℂ := (c + x : ℝ) + I * (η * ε : ℝ)

theorem shellComplexPoint_re (c η ε x : ℝ) : (shellComplexPoint c η ε x).re = c + x := by
  simp [shellComplexPoint]

theorem shellComplexPoint_hasDerivAt (c η ε x : ℝ) :
    HasDerivAt (shellComplexPoint c η ε) 1 x := by
  have h := ((hasDerivAt_id x).const_add c).ofReal_comp.add_const (I * (η * ε : ℝ))
  simpa only [id_eq, Complex.ofReal_one] using h

theorem shellComplexPoint_zero (c η x : ℝ) : shellComplexPoint c η 0 x = (c + x : ℝ) := by
  simp [shellComplexPoint]

theorem shellComplexPoint_difference_norm {c η ε x : ℝ} (hη : η ^ 2 = 1) (hε : 0 ≤ ε) :
    ‖shellComplexPoint c η ε x - shellComplexPoint c η 0 x‖ = ε := by
  have hηabs : |η| = 1 := by
    rcases sq_eq_one_iff.mp hη with h | h <;> simp [h]
  simp only [shellComplexPoint, mul_zero, Complex.ofReal_zero, add_zero, add_sub_cancel_left,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    hηabs, abs_of_nonneg hε]

theorem shellComplexPoint_mem_ball {c η ε x : ℝ} (_hc : 0 < c)
    (hη : η ^ 2 = 1) (hε : 0 ≤ ε) (hεc : ε ≤ c / 4) (hx : x ∈ Icc (-(c / 4)) (c / 4)) :
    shellComplexPoint c η ε x ∈ Metric.closedBall (c : ℂ) (c / 2) := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hηabs : |η| = 1 := by
    rcases sq_eq_one_iff.mp hη with h | h <;> simp [h]
  have he : shellComplexPoint c η ε x - (c : ℂ) = (x : ℂ) + I * (η * ε : ℝ) := by
    simp only [shellComplexPoint, Complex.ofReal_add]
    ring
  rw [he]
  have habs : |x| ≤ c / 4 := abs_le.mpr hx
  have hn := norm_add_le (x : ℂ) (I * (η * ε : ℝ))
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    hηabs, abs_of_nonneg hε] at hn
  linarith

theorem shell_ball_right_half_plane {c : ℝ} (hc : 0 < c) :
    Metric.closedBall (c : ℂ) (c / 2) ⊆ {z : ℂ | 0 < z.re} := by
  intro z hz
  have hn : ‖z - (c : ℂ)‖ ≤ c / 2 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  have hr := (neg_le_abs (z - (c : ℂ)).re).trans (Complex.abs_re_le_norm (z - (c : ℂ)))
  simp only [Complex.sub_re, Complex.ofReal_re] at hr
  change 0 < z.re
  linarith

theorem analytic_shell_point_hasDerivAt {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re})
    {c : ℝ} (hc : 0 < c) (η ε : ℝ) {x : ℝ}
    (hx : x ∈ Icc (-(c / 4)) (c / 4)) :
    HasDerivAt (fun x : ℝ => G (shellComplexPoint c η ε x))
      (deriv G (shellComplexPoint c η ε x)) x := by
  have hz : shellComplexPoint c η ε x ∈ {z : ℂ | 0 < z.re} := by
    rw [mem_setOf_eq, shellComplexPoint_re]
    linarith [hx.1]
  have h := ((hG _ hz).differentiableAt.hasDerivAt).comp x (shellComplexPoint_hasDerivAt c η ε x)
  simpa only [mul_one, Function.comp_def] using h

/-- The common constants control both the numerator and its derivative,
uniformly in the entire compact shell chart and all small regulators. -/
theorem analytic_shell_C1_bounds {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re})
    {c : ℝ} (hc : 0 < c) :
    ∃ C0 C1 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧
      ∀ (η ε x : ℝ), η ^ 2 = 1 → 0 ≤ ε → ε ≤ c / 4 →
        x ∈ Icc (-(c / 4)) (c / 4) →
        ‖G (shellComplexPoint c η ε x) - G (shellComplexPoint c η 0 x)‖ ≤ C0 * ε ∧
        ‖deriv G (shellComplexPoint c η ε x) - deriv G (shellComplexPoint c η 0 x)‖ ≤ C1 * ε := by
  have hsub := shell_ball_right_half_plane hc
  obtain ⟨C0, hC0⟩ := (isCompact_closedBall (c : ℂ) (c / 2)).exists_bound_of_continuousOn
    ((hG.deriv.continuousOn).mono hsub)
  obtain ⟨C1, hC1⟩ := (isCompact_closedBall (c : ℂ) (c / 2)).exists_bound_of_continuousOn
    ((hG.deriv.deriv.continuousOn).mono hsub)
  refine ⟨max 0 C0, max 0 C1, le_max_left _ _, le_max_left _ _, ?_⟩
  intro η ε x hη hε hεc hx
  have hbase := shellComplexPoint_mem_ball hc hη (le_refl (0 : ℝ)) (by positivity) hx
  have hshift := shellComplexPoint_mem_ball hc hη hε hεc hx
  constructor
  · have h := (convex_closedBall (c : ℂ) (c / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hG z (hsub hz)).differentiableAt)
      (fun z hz => (hC0 z hz).trans (le_max_right 0 C0)) hbase hshift
    rwa [shellComplexPoint_difference_norm hη hε] at h
  · have h := (convex_closedBall (c : ℂ) (c / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hG.deriv z (hsub hz)).differentiableAt)
      (fun z hz => (hC1 z hz).trans (le_max_right 0 C1)) hbase hshift
    rwa [shellComplexPoint_difference_norm hη hε] at h

end UV
