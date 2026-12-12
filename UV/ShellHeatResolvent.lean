import UV.ShellHeatCorr

noncomputable section
namespace UV.ShellHeat
open MeasureTheory Set Metric Filter Real
open scoped Topology RealInnerProductSpace

variable {n : ℕ} {T δ : ℝ} (K : Neumann n) {x y : V n}

open Bornology
variable {L : ℝ} (A : V 4 →ₗᵢ[ℝ] V n)

/-- The resolvent matrix element in its heat-semigroup representation,
with both endpoints on the same normalized ball. -/
def resolvent (L : ℝ) (Q : V 4) :=
  ∫ s in Ioi (0:ℝ), (exp (-(‖Q‖^2)*s):ℂ)*corr K (s/L^2) (L • A Q)

theorem resolvent_int (hL : 0 < L) {Q : V 4} (hQ : 0 < ‖Q‖) :
    IntegrableOn (fun s : ℝ => (exp (-(‖Q‖^2)*s):ℂ)*corr K (s/L^2) (L • A Q)) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (by exact neg_lt_zero.mpr (by positivity) : -(‖Q‖^2) < 0) 0).mono' ?_ ?_
  · exact ((by fun_prop : Measurable (fun s : ℝ => (exp (-(‖Q‖^2)*s):ℂ))).mul
      ((corr_meas K).comp (by fun_prop : Measurable (fun s : ℝ => (s/L^2,L • A Q))))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change 0 < s at hs
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_of_le_one_right (exp_pos _).le (corr_norm K (by positivity) _)

def scaled (L : ℝ) (Q : V 4) (r : ℝ) :=
  (exp (-r):ℂ)*corr K (r/(L^2*‖Q‖^2)) (L • A Q)

theorem scale_identity (hL : 0 < L) {Q : V 4} (hQ : 0 < ‖Q‖) :
    ‖Q‖^2 • resolvent K A L Q = ∫ r in Ioi (0:ℝ), scaled K A L Q r := by
  have he := integral_comp_mul_left_Ioi (scaled K A L Q) 0 (by positivity : 0 < ‖Q‖^2)
  rw [mul_zero] at he
  have hf : resolvent K A L Q = ∫ s in Ioi (0:ℝ), scaled K A L Q (‖Q‖^2*s) := by
    apply integral_congr_ae
    filter_upwards with s
    rw [scaled,neg_mul,show ‖Q‖^2*s/(L^2*‖Q‖^2) = s/L^2 by field_simp]
  rw [hf,he,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]

theorem inclusive_ball (hL : 0 < L) :
    Tendsto (fun Q : V 4 => ‖Q‖^2 • resolvent K A L Q) (cobounded (V 4)) (𝓝 (1/2:ℂ)) := by
  letI := countable_Q
  have hc : (∫ r in Ioi (0:ℝ), (exp (-2*r):ℂ)) = 1/2 := by
    rw [integral_complex_ofReal,integral_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0)]
    norm_num
  rw [← hc]
  refine Tendsto.congr' (f₁:=fun Q => ∫ r in Ioi (0:ℝ), scaled K A L Q r)
    (large_Q.mono fun Q hQ => (scale_identity K A hL hQ).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun r : ℝ => exp (-r)) ?_ ?_ ?_ ?_
  · filter_upwards with Q
    exact ((by fun_prop : Measurable (fun r : ℝ => (exp (-r):ℂ))).mul
      ((corr_meas K).comp (by fun_prop : Measurable
        (fun r : ℝ => (r/(L^2*‖Q‖^2),L • A Q))))).aestronglyMeasurable
  · filter_upwards [large_Q] with Q hQ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change 0 < r at hr
    rw [scaled,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_right (exp_pos _).le (corr_norm K (by positivity) _)
  · simpa [IntegrableOn] using integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ) < 0) 0
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [show -2*r = -r + -r by ring,Real.exp_add,Complex.ofReal_mul]
  exact (corr_limit K A hL (mem_Ioi.mp hr)).const_mul _

end UV.ShellHeat
