import UV.FreeQuadrature

/-! Asymptotic control of both singular factors in the boundary form. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.FreeSlope
open UV.FreeSlopeTip WeightedRadialCurvatureSource WeightedRadialCurvature AbsoluteContinuity

variable {C r t u : ℝ}

theorem depth_pullback (H : normal C) {F : ℝ → ℝ} {L : ℝ}
    (h : Tendsto (fun t => F (depth C t)) (𝓝[>] 0) (𝓝 L)) :
    Tendsto F (𝓝[>] 0) (𝓝 L) := by
  apply tendsto_def.mpr
  intro S hs
  obtain ⟨t,ht,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h hs)
  have hd := length_inc H.1 ht
  have hz : depth C 0 = 0 := by simp [depth]
  rw [hz] at hd
  apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
  refine ⟨depth C t,hd,?_⟩
  intro r hr
  have hc := (intervalIntegral.differentiable_integral_of_continuous
    (length_cont H.1) (a:=0)).continuous
  obtain ⟨s,hs',rfl⟩ := intermediate_value_Ioo ht.le (show ContinuousOn (depth C) (Icc 0 t)
    from hc.continuousOn) (show r∈Ioo (depth C 0) (depth C t) by rwa [hz])
  exact he hs'

theorem w_tip (H : normal C) :
    Tendsto (fun r => r^2*w C r) (𝓝[>] 0) (𝓝 12) := by
  apply depth_pullback H
  have h := (depth_speed_tip H.1).1.pow 2
  have e : (2/speed C 0)^2=12 := by
    rw [div_pow,speed,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [(at_depth H ht).1,div_pow]
  ring

theorem g_tip (H : normal C) :
    Tendsto (fun r => r^3*g C r) (𝓝[>] 0) (𝓝 24) := by
  apply depth_pullback H
  refine (depth_speed_tip H.1).2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [(at_depth H ht).2]

theorem inside : ∀ᶠ r in 𝓝[>] (0:ℝ),r∈Ioc (0:ℝ) 1 :=
  mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨1,mem_Ioi.mpr zero_lt_one,subset_rfl⟩

theorem tip_zero {f p : ℝ → ℝ} (D : SourceFiniteCurvatureProfile f p) :
    Tendsto (fun r => f r/r^3) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r => p r/r^2) (𝓝[>] 0) (𝓝 0) := by
  have hi : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 1] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (inside.mono fun _ hr => Ioc_subset_Icc_self hr))
  obtain ⟨hf,hp⟩ := source_tip_quotients D
  refine ⟨hf.mono_left hi,?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.norm_eq_abs,abs_div,abs_pow,sq_abs] using hp.mono_left hi

end UV.FreeSlope
