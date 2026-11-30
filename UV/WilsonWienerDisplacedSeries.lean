import UV.WilsonWienerHeatWeight

/-! Absolute cosine series for (1−cos h) times the physical off-diagonal
kernel, with the original proper-time integral and the charged zero mode. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Filter MeasureTheory ContinueNormalHolonomy

theorem displaced_cosine_series : ∃ c : ℤ → ℝ, Summable (fun n => |c n|) ∧
    ∀ h : ℝ, HasSum (fun n : ℤ => c n * cos ((n:ℝ)*h))
      ((1-cos h)*wilsonDisplacedKernel h) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let b := fun n t => transverseHeatWeight t*variationWeight t n
  let v := fun n t => transverseHeatWeight t*heatDifference t n
  have ae : ∀ᵐ t ∂μ, 0<t := ae_restrict_mem measurableSet_Ioi
  have mb (n : ℤ) : Measurable (b n) := by
    apply transverse_weight_measurable.mul; dsimp [variationWeight,heatStep,heatAxis]; fun_prop
  have mv (n : ℤ) : Measurable (v n) := by
    apply transverse_weight_measurable.mul; dsimp [heatDifference,heatStep,heatAxis]; fun_prop
  have nb (n : ℤ) (t : ℝ) (ht : 0<t) : 0≤b n t :=
    mul_nonneg (transverse_weight_nonneg ht.le) (by dsimp [variationWeight]; positivity)
  have bs (t : ℝ) (ht : 0<t) : HasSum (fun n => b n t) (transverseHeatWeight t*2) :=
    (variation_sum ht).mul_left _
  have bi : Integrable (fun t => ∑' n,b n t) μ := (transverse_weight_integrable.mul_const 2).congr
    (ae.mono fun t ht => (bs t ht).tsum_eq.symm)
  have hsb := hasSum_integral_of_dominated_convergence (μ:=μ) (F:=b) b
    (fun n => (mb n).aestronglyMeasurable) (fun n => ae.mono fun t ht => (Real.norm_of_nonneg (nb n t ht)).le)
    (ae.mono fun t ht => (bs t ht).summable) bi (ae.mono fun t ht => bs t ht)
  have ib (n : ℤ) : Integrable (b n) μ := bi.mono' (mb n).aestronglyMeasurable (ae.mono fun t ht => by
    rw [Real.norm_of_nonneg (nb n t ht)]
    exact (bs t ht).summable.le_tsum n (fun j _ => nb j t ht))
  have vb (n : ℤ) (t : ℝ) (ht : 0<t) : ‖v n t‖ ≤ b n t := by
    dsimp only [b,v]; rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (transverse_weight_nonneg ht.le)]
    exact mul_le_mul_of_nonneg_left (heat_difference_bound t n) (transverse_weight_nonneg ht.le)
  let c := fun n => ∫ t,v n t ∂μ
  have sc : Summable (fun n => |c n|) := by
    apply hsb.summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    intro n
    exact (norm_integral_le_integral_norm (μ:=μ) (v n)).trans (integral_mono_ae
      ((ib n).mono' (mv n).aestronglyMeasurable (ae.mono (vb n))).norm (ib n) (ae.mono (vb n)))
  refine ⟨c,sc,fun h => ?_⟩
  let F := fun n t => v n t*cos ((n:ℝ)*h)
  have per (t : ℝ) (ht : 0<t) : HasSum (fun n => F n t) ((1-cos h)*(t*exp (-t)*wilsonAxisHeat t h)) := by
    convert (heat_cosine_difference ht h).mul_left (transverseHeatWeight t) using 1
    · funext n; dsimp only [F,v]; ring
    · rw [wilson_axis_heat_fourier ht]; dsimp only [transverseHeatWeight,heatAxis]; ring
  have series := hasSum_integral_of_dominated_convergence (μ:=μ) (F:=F) b
    (fun n => ((mv n).mul measurable_const).aestronglyMeasurable)
    (fun n => ae.mono fun t ht => by
      dsimp only [F]; rw [norm_mul,Real.norm_eq_abs (cos _)]
      exact (mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)).trans (vb n t ht))
    (ae.mono fun t ht => (bs t ht).summable) bi (ae.mono per)
  simpa only [F,c,integral_mul_const,integral_const_mul,wilsonDisplacedKernel,μ] using series

end UV.WilsonWiener
