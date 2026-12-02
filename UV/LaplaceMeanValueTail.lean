import UV.WardCommonCutoff
import UV.ScaledScalarParameters

/-! The literal symmetric mean-value tail estimate used before the common-cutoff
Ward translation. Finite nonnegative-supported heat laws may include zero atoms. -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology

namespace UV

 theorem laplace_kernel_mean_value_tail (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) (Q k : DiracMomentum)
    (hk : 0 < ‖k‖) (hQ : 2 * ‖Q‖ ≤ ‖k‖) :
    |laplace ρ (‖k + Q‖ ^ 2) - laplace ρ (‖k - Q‖ ^ 2)| ≤
      (32 * ‖Q‖ / ‖k‖) * laplace ρ (‖k‖ ^ 2 / 8) := by
  have hplus : ‖k‖ / 2 ≤ ‖k + Q‖ := by
    have hh := norm_sub_norm_le k (-Q)
    rw [norm_neg, sub_neg_eq_add] at hh
    linarith
  have hminus : ‖k‖ / 2 ≤ ‖k - Q‖ := by
    have hh := norm_sub_norm_le k Q
    linarith
  have hpplus : 0 < ‖k + Q‖ := by linarith
  have hpminus : 0 < ‖k - Q‖ := by linarith
  have hmin : ‖k‖ ^ 2 / 4 ≤ min (‖k + Q‖ ^ 2) (‖k - Q‖ ^ 2) := by
    apply le_min
    · have hh := mul_self_le_mul_self (by positivity : 0 ≤ ‖k‖ / 2) hplus
      nlinarith
    · have hh := mul_self_le_mul_self (by positivity : 0 ≤ ‖k‖ / 2) hminus
      nlinarith
  have hdiffnorm : |‖k + Q‖ ^ 2 - ‖k - Q‖ ^ 2| ≤ 4 * ‖k‖ * ‖Q‖ := by
    rw [norm_add_sq_real, norm_sub_sq_real,
      show ‖k‖ ^ 2 + 2 * inner ℝ k Q + ‖Q‖ ^ 2 -
        (‖k‖ ^ 2 - 2 * inner ℝ k Q + ‖Q‖ ^ 2) = 4 * inner ℝ k Q by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm k Q) (by norm_num)).trans_eq (by ring)
  have hcoef : 2 * |‖k + Q‖ ^ 2 - ‖k - Q‖ ^ 2| /
      min (‖k + Q‖ ^ 2) (‖k - Q‖ ^ 2) ≤ 32 * ‖Q‖ / ‖k‖ := by
    calc
      _ ≤ 2 * |‖k + Q‖ ^ 2 - ‖k - Q‖ ^ 2| / (‖k‖ ^ 2 / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hmin
      _ ≤ (8 * ‖k‖ * ‖Q‖) / (‖k‖ ^ 2 / 4) :=
        div_le_div_of_nonneg_right (by nlinarith [hdiffnorm]) (by positivity)
      _ = _ := by field_simp; ring
  have hF0 (u : ℝ) : 0 ≤ laplace ρ u := integral_nonneg (fun _ => Real.exp_nonneg _)
  have hFmin : laplace ρ (min (‖k + Q‖ ^ 2) (‖k - Q‖ ^ 2) / 2) ≤ laplace ρ (‖k‖ ^ 2 / 8) :=
    nonnegative_laplace_antitone ρ hp (by positivity) (by linarith)
  have hFdiff : |laplace ρ (‖k + Q‖ ^ 2) - laplace ρ (‖k - Q‖ ^ 2)| ≤
      (32 * ‖Q‖ / ‖k‖) * laplace ρ (‖k‖ ^ 2 / 8) := by
    exact (nonnegative_laplace_difference ρ hp (by positivity) (by positivity)).trans
      (mul_le_mul hcoef hFmin (hF0 _) (by positivity))
  exact hFdiff

/-- The source's dimensional a² scale is an actual pushforward, not a
renaming of a profile. No positive-moment or zero-atom restriction is needed. -/
theorem scaled_laplace_kernel_mean_value_tail (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) (a : ℝ) (Q k : DiracMomentum)
    (hk : 0 < ‖k‖) (hQ : 2 * ‖Q‖ ≤ ‖k‖) :
    |laplace ρ (a ^ 2 * ‖k + Q‖ ^ 2) - laplace ρ (a ^ 2 * ‖k - Q‖ ^ 2)| ≤
      (32 * ‖Q‖ / ‖k‖) * laplace ρ (a ^ 2 * (‖k‖ ^ 2 / 8)) := by
  have hs : ∀ᵐ τ ∂scaledPositiveHeatLaw a ρ, 0 ≤ τ := by
    rw [scaledPositiveHeatLaw, ae_map_iff (by fun_prop) measurableSet_Ici]
    filter_upwards [hp] with τ hτ
    exact mul_nonneg (sq_nonneg a) hτ
  simpa only [scaledPositiveHeatLaw_laplace] using
    laplace_kernel_mean_value_tail (scaledPositiveHeatLaw a ρ) hs Q k hk hQ

end UV
