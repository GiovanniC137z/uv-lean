import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Complexification of an actual one-dimensional real analytic germ.
The complex power series is built from the original real multilinear
coefficients; its radius is proved equal by coefficient norm equality.
Evenness is preserved by explicit symmetrization, with no holomorphic
extension assumption. -/

noncomputable section
open Filter Set Metric
open scoped Topology NNReal ENNReal

namespace UV

def complexifiedRealSeries (p : FormalMultilinearSeries ℝ ℝ ℂ) :
    FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ p.coeff

theorem complexified_real_series_norm (p : FormalMultilinearSeries ℝ ℝ ℂ) (n : ℕ) :
    ‖complexifiedRealSeries p n‖ = ‖p n‖ := by
  rw [complexifiedRealSeries, FormalMultilinearSeries.ofScalars_norm,
    FormalMultilinearSeries.norm_apply_eq_norm_coef]

theorem complexified_real_series_radius (p : FormalMultilinearSeries ℝ ℝ ℂ) :
    (complexifiedRealSeries p).radius = p.radius := by
  apply le_antisymm
  · exact FormalMultilinearSeries.radius_le_of_le (fun n => (complexified_real_series_norm p n).symm.le)
  · exact FormalMultilinearSeries.radius_le_of_le (fun n => (complexified_real_series_norm p n).le)

theorem complexified_real_series_on_real (p : FormalMultilinearSeries ℝ ℝ ℂ) (t : ℝ) :
    (complexifiedRealSeries p).sum (t : ℂ) = p.sum t := by
  apply tsum_congr
  intro n
  rw [complexifiedRealSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_pow, mul_comm]

theorem real_analytic_even_complex_germ {f : ℝ → ℂ}
    (hf : AnalyticAt ℝ f 0) (heven : ∀ t, f (-t) = f t) :
    ∃ (R : ℝ) (F : ℂ → ℂ), 0 < R ∧ AnalyticOnNhd ℂ F (ball 0 R) ∧
      (∀ z, F (-z) = F z) ∧ (∀ t : ℝ, ‖t‖ < R → F (t : ℂ) = f t) := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨r0, hr0, hrr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr : (0 : ℝ) < r0 := by exact_mod_cast hr0
  have hqpos : 0 < (complexifiedRealSeries p).radius := by
    rw [complexified_real_series_radius]
    exact hp.radius_pos
  have hqr : (r0 : ℝ≥0∞) < (complexifiedRealSeries p).radius := by
    rw [complexified_real_series_radius]
    exact hrr.trans_le hp.r_le
  let G := (complexifiedRealSeries p).sum
  have hGa : AnalyticOnNhd ℂ G (ball 0 (r0 : ℝ)) := by
    intro z hz
    apply ((complexifiedRealSeries p).hasFPowerSeriesOnBall hqpos).analyticAt_of_mem
    apply lt_trans _ hqr
    rw [edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_coe_iff (norm_nonneg z)).mpr (by simpa using hz)
  have hGe : ∀ t : ℝ, ‖t‖ < (r0 : ℝ) → G (t : ℂ) = f t := by
    intro t ht
    rw [show G (t : ℂ) = p.sum t from complexified_real_series_on_real p t]
    symm
    have hm : t ∈ EMetric.ball (0 : ℝ) r := by
      change edist t 0 < r
      rw [edist_dist, dist_zero_right]
      exact ((ENNReal.ofReal_lt_coe_iff (norm_nonneg t)).mpr ht).trans hrr
    simpa only [zero_add] using hp.sum hm
  let F : ℂ → ℂ := fun z => (G z + G (-z)) / 2
  refine ⟨(r0 : ℝ), F, hr, ?_, ?_, ?_⟩
  · intro z hz
    have hnz : -z ∈ ball 0 (r0 : ℝ) := by simpa only [mem_ball, dist_zero_right, norm_neg] using hz
    exact ((hGa z hz).add ((hGa (-z) hnz).comp analyticAt_id.neg)).div
      analyticAt_const (by norm_num)
  · intro z
    dsimp only [F]
    rw [neg_neg, add_comm]
  · intro t ht
    dsimp only [F]
    rw [hGe t ht, ← Complex.ofReal_neg, hGe (-t) (by simpa using ht), heven]
    ring

end UV
