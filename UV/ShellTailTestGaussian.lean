import UV.ShellTailTestResults
import Mathlib.Probability.Distributions.Gaussian.Real

noncomputable section
namespace UV.ShellTailTest
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped Topology

def mark (L Q x : ℝ) := exp (-(L^2*Q^2*x^2))

theorem characteristic (L Q x : ℝ) :
    (∫ ξ : ℝ, Complex.exp (((Q * (√2 * L * x * ξ):ℝ):ℂ)*Complex.I) ∂gaussianReal 0 1) =
      (mark L Q x : ℂ) := by
  simp_rw [←mul_assoc Q,Complex.ofReal_mul (Q * √2 * L * x)]
  rw [←charFun_apply_real,charFun_gaussianReal,mark,Complex.ofReal_exp]
  congr 1
  have h : ((√2:ℝ):ℂ)^2 = 2 := by rw [←Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]; simp
  push_cast
  ring_nf
  rw [h]
  ring

theorem mark_le (L Q x : ℝ) : ‖mark L Q x‖ ≤ 1 := by
  rw [mark,Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

theorem rotated_limit {L : ℝ} (hL : 0 < L) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ r ∂ν, r ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun Q => deriv (deriv (response (profile ν (mark L Q)))) 0) atTop (𝓝 1) := by
  let F := fun Q => profile ν (mark L Q)
  have hc := hs.mono (fun _ h => Ioc_subset_Icc_self h)
  have hF (Q : ℝ) : Continuous (F Q) :=
    profile_continuous ν hc (by unfold mark; fun_prop)
  have h1 (Q θ : ℝ) : ‖F Q θ‖ ≤ 1 := by
    have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun r => mark L Q (r*cos θ))
      (C := 1) (.of_forall fun _ => mark_le _ _ _)
    simpa [F,profile] using h
  have ht (θ : ℝ) (hθ : θ ∈ Ioo (-(π/2)) (π/2)) :
      Tendsto (fun Q => F Q θ) atTop (𝓝 0) := by
    have hlim (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) :
        Tendsto (fun Q => mark L Q (r*cos θ)) atTop (𝓝 0) := by
      have hp := hr.1
      have hp' := cos_pos_of_mem_Ioo hθ
      have hu : Tendsto (fun Q : ℝ => L^2*Q^2*(r*cos θ)^2) atTop atTop :=
        ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).const_mul_atTop
          (show 0 < L^2 by positivity)).atTop_mul_const (by positivity)
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := ν) (F := fun Q r => mark L Q (r*cos θ)) (f := fun _ => 0) (fun _ => 1)
      (.of_forall fun Q => by unfold mark; fun_prop)
      (.of_forall fun _ => .of_forall fun _ => mark_le _ _ _) (integrable_const _) (hs.mono hlim)
    simpa [F,profile] using h
  let J := Ioo (-(π/2)) (π/2)
  have hm (Q : ℝ) : Continuous (fun θ => cos θ * F Q θ) := continuous_cos.mul (hF Q)
  have hb (Q θ : ℝ) : ‖cos θ * F Q θ‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ (abs_cos_le_one θ) (norm_nonneg _) (h1 _ _)
  have htop := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict J) (F := fun Q θ => cos θ * F Q θ) (f := fun _ => 0)
    (fun _ => 1) (.of_forall fun Q => (hm Q).aestronglyMeasurable)
    (.of_forall fun Q => .of_forall (hb Q)) (integrable_const _)
    ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ => by simpa using (ht θ hθ).const_mul (cos θ))
  rw [integral_zero] at htop
  have h := (htop.div_const 2).const_sub 1
  rw [zero_div,sub_zero] at h
  apply h.congr
  intro Q
  rw [relative_contact ν hc (by unfold mark; fun_prop)]
  simp only [response,sub_zero,zero_sub,zero_add,intervalIntegral.integral_of_le
    (show -(π/2) ≤ π/2 by linarith [pi_pos]),integral_Ioc_eq_integral_Ioo]
  simp [mark,F,J]

end UV.ShellTailTest
