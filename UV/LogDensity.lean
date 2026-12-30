import UV.LogClock

/-! Convert the Friedrichs asymptotic into a scaled log estimate before adding the determinant. No assumption on the density away from the tip enters this step. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.LogProfile
local notation "V" => OSFourSpace
variable {a m δ σ R L κ r : ℝ}



variable {β c q K : ℝ} {f w : ℝ → ℝ}

theorem vanishing : Tendsto (fun r : ℝ => r^2 * log r) (𝓝[>] 0) (𝓝 0) := by
  simpa only [show (2:ℝ)=↑(2:ℕ) by norm_num,rpow_natCast,mul_comm] using
    tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<2)

theorem square_zero : Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝 0) := by
  simpa using (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).pow 2

theorem double_zero : Tendsto (fun r : ℝ => r^2*log (ell r)) (𝓝[>] 0) (𝓝 0) := by
  have ht := vanishing.neg
  rw [neg_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [ell_top.eventually_ge_atTop 1] with r hr using
      mul_nonneg (sq_nonneg _) (log_nonneg hr)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  rw [←mul_neg]
  exact mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos (ell_pos hr)).trans
    (sub_le_self _ zero_le_one)) (sq_nonneg _)

theorem cusp_log (hc : 0<c) (he : f =ᶠ[𝓝[>] (0:ℝ)] cusp c β) :
    Tendsto (fun r => r^2*log (f r)) (𝓝[>] 0) (𝓝 0) := by
  have h := ((square_zero.mul_const (log c)).add (vanishing.const_mul 3)).sub
    (double_zero.const_mul β)
  simp only [zero_mul,mul_zero,add_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [he,Ioo_mem_nhdsGT zero_lt_one] with r ht hr
  have hp := ell_pos hr
  have hr' := hr.1
  rw [ht,cusp,log_mul (by positivity) (by positivity),log_mul hc.ne' (by positivity),
    log_pow,log_rpow hp]
  push_cast
  ring

def corrected (N q : ℝ) (w f : ℝ → ℝ) (a r : ℝ) :=
  r^2*(log (w r)+2*q*time f a r-N*log r)

theorem density_log (hc : 0<c) (he : f =ᶠ[𝓝[>] (0:ℝ)] cusp c β) (hK : 0<K)
    (hw : Tendsto (fun r => w r/(f r*exp (-2*q*time f a r))) (𝓝[>] 0) (𝓝 K)) :
    (∀ᶠ r in 𝓝[>] (0:ℝ), 0<w r) ∧
    ∀ N : ℝ, Tendsto (corrected N q w f a) (𝓝[>] 0) (𝓝 0) := by
  have hf : ∀ᶠ r in 𝓝[>] (0:ℝ), 0<f r := by
    filter_upwards [he,Ioo_mem_nhdsGT zero_lt_one] with r h hr
    have := ell_pos hr
    have := hr.1
    rw [h,cusp]
    positivity
  have hw' : ∀ᶠ r in 𝓝[>] (0:ℝ), 0<w r := by
    filter_upwards [hf,hw.eventually_const_lt hK] with r hp h
    simpa only [zero_mul] using ((lt_div_iff₀ (mul_pos hp (exp_pos _))).mp h)
  refine ⟨hw',fun N => ?_⟩
  have h := ((square_zero.mul (hw.log hK.ne')).add (cusp_log hc he)).sub (vanishing.const_mul N)
  simp only [zero_mul,mul_zero,add_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [hf,hw'] with r h1 h2
  rw [corrected,log_div h2.ne' (by positivity),log_mul h1.ne' (exp_pos _).ne',log_exp]
  ring

end UV.LogProfile
