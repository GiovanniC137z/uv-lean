import UV.FreeNormalization

/-! Uniform two-sided quadrature bounds, sufficient to control the error after returning to the proper radius. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.FreeSlope
open UV.FreeSlopeTip WeightedRadialCurvatureSource WeightedRadialCurvature AbsoluteContinuity

variable {C r t u : ℝ}

theorem depth_bounds (hc : 0<C) (ht : 0<t) :
    2*t/speed C t ≤ depth C t ∧ depth C t ≤ 2*t/speed C 0 := by
  have hm (x y : ℝ) (hx : 0≤x) (hy : x≤y) : speed C x ≤ speed C y :=
    Real.sqrt_le_sqrt (add_le_add_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy _) hc.le) _)
  have hi := (length_cont hc).intervalIntegrable (μ:=volume) 0 t
  have hlo := intervalIntegral.integral_mono_on ht.le
    (intervalIntegrable_const (c:=2/speed C t)) hi
    (fun u hu => div_le_div_of_nonneg_left zero_le_two (speed_pos hc _) (hm _ _ hu.1 hu.2))
  have hhi := intervalIntegral.integral_mono_on ht.le hi
    (intervalIntegrable_const (c:=2/speed C 0))
    (fun u hu => div_le_div_of_nonneg_left zero_le_two (speed_pos hc _) (hm _ _ le_rfl hu.1))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hlo hhi
  rw [←mul_div_assoc,mul_comm t] at hlo hhi
  exact ⟨hlo,hhi⟩

theorem depth_transfer (H : normal C) (P : ℝ → Prop)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ),P (depth C t)) : ∀ᶠ r in 𝓝[>] (0:ℝ),P r := by
  obtain ⟨t,ht,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
  refine ⟨depth C t,mem_Ioi.mpr (depth_pos H.1 ht),?_⟩
  intro r hr
  have hc : Continuous (depth C) :=
    (intervalIntegral.differentiable_integral_of_continuous (length_cont H.1)).continuous
  obtain ⟨s,hs',rfl⟩ := intermediate_value_Ioo (mem_Ioi.mp ht).le hc.continuousOn
    (show r∈Ioo (depth C 0) (depth C t) by simpa only [show depth C 0=0 by simp [depth]] using hr)
  exact he hs'

theorem speed_square (hc : 0<C) (u : ℝ) : speed C u^2 = 1/3+C*u^6 :=
  Real.sq_sqrt (by positivity)

theorem speed_near (hc : 0<C) : ∀ᶠ t in 𝓝[>] (0:ℝ),speed C t≤2 := by
  have h : Continuous (speed C) := by unfold speed;fun_prop
  have he : speed C 0<2 := by
    have hh := speed_square hc 0
    norm_num at hh
    nlinarith
  exact ((h.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds he)

end UV.FreeSlope
