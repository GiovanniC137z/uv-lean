import UV.MovingClock

/-! The h-dependent constant in the true log-density, including any fixed polynomial test. No uniformity in the family is used. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.WeightedRadial UV.WeightedRadialSource UV.FreeSlopeTip
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
namespace UV.MovingCollar
variable {f F g ψ η : ℝ → ℝ} {h q E M K c b x r : ℝ}


variable {u χ : ℝ → ℝ} {d : ℝ}


theorem individual (D : Switch d u χ) (hh : 0<h) (hd : 2*h<d) {w : ℝ → ℝ}
    (hw : GroundLaw (metric u χ h) q w) :
    (∀ᶠ r in 𝓝[>] (0:ℝ),0<w r) ∧
    ∀ N : ℝ, Tendsto (fun r => r^3*(log (w r)-N*log r)) (𝓝[>] (0:ℝ)) (𝓝 (-2*q*h^2/3)) := by
  obtain ⟨A,_,_,_,_,⟨K,hK,H⟩,_⟩ := hw
  let F := profileExtension (metric u χ h)
  have he (y) (hy : y∈Ioc (0:ℝ) h) : F y=y^4/h^2 := by
    rw [show F y=_ from profileExtension_eq _ ⟨hy.1.le,by linarith [D.compact,hy.2]⟩]
    exact central D hh hd (Ioc_subset_Icc_self hy)
  have fp := extension_positive A
  have hc := core_clock (extension_continuous A) fp hh he
  have hw' : ∀ᶠ r in 𝓝[>] (0:ℝ), 0<w r := by
    filter_upwards [self_mem_nhdsWithin,H.eventually_const_lt hK] with r (hr : 0<r) h0
    simpa only [zero_mul] using ((lt_div_iff₀ (mul_pos (fp _ hr) (exp_pos _))).mp h0)
  refine ⟨hw',fun N => ?_⟩
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl : Tendsto (fun r : ℝ => log r*r^3) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<↑(3:ℕ)))
  have h0 := hid.pow 3
  norm_num at h0
  have ht := (((h0.mul (H.log hK.ne')).add (hl.const_mul (4-N))).sub
    (h0.mul_const (log (h^2)))).sub (hc.const_mul (2*q))
  rw [show -2*q*h^2/3 = 0*log K+(4-N)*0-0*log (h^2)-2*q*(h^2/3) by ring]
  apply ht.congr'
  filter_upwards [Ioc_mem_nhdsGT hh,hw'] with r hr hw1
  have hF : 0<F r := fp _ hr.1
  have hr' := hr.1
  rw [log_div hw1.ne' (mul_pos hF (exp_pos _)).ne',log_mul hF.ne' (exp_pos _).ne',log_exp,
    he r hr, log_div (by positivity) (by positivity),log_pow]
  push_cast
  ring

end UV.MovingCollar
