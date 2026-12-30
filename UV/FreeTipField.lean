import UV.FreeProfile

/-! Evaluate both endpoint limits and recover the primitive of the reciprocal squared speed. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.FreeSlope
open UV.FreeSlopeTip WeightedRadialCurvatureSource WeightedRadialCurvature AbsoluteContinuity

variable {C r t u : ℝ}

theorem at_zero : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds

theorem tangent_tip (H : normal C) :
    Tendsto (fun r => tangent C r/r^3) (𝓝[>] 0) (𝓝 (√C/14)) := by
  have h := ((((w_tip H).pow 2).mul (best_tip H)).div_const 2).const_sub (3*√C)
  have hl := h.div (g_tip H) (by norm_num)
  rw [show (3*√C-12^2*(√C/56)/2)/24=√C/14 by ring] at hl
  refine hl.congr' ?_
  filter_upwards [inside] with r hr
  have hg := g_pos H hr
  have hp := hr.1
  simp only [Pi.div_apply]
  rw [best,tangent,if_neg hp.ne',if_neg hp.ne']
  field_simp
  ring

theorem q_zero (H : normal C) : Tendsto (Q C) (𝓝[>] 0) (𝓝 0) := by
  have h := (at_zero.sub ((((w_tip H).div (g_tip H) (by norm_num)).mul at_zero).const_mul 2)).div_const (3*C)
  simp only [mul_zero,sub_zero,zero_div] at h
  refine h.congr' ?_
  filter_upwards [inside] with r hr
  have hg := g_pos H hr
  have hp := hr.1
  unfold Q
  simp only [Pi.div_apply]
  field_simp

theorem transfer_zero {F : ℝ → ℝ} {L : ℝ} {n : ℕ} (hn : 0<n)
    (h : Tendsto (fun r => F r/r^n) (𝓝[>] 0) (𝓝 L)) :
    Tendsto F (𝓝[>] 0) (𝓝 0) := by
  have hh := h.mul (at_zero.pow n)
  rw [zero_pow hn.ne',mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [inside] with r hr
  exact div_mul_cancel₀ _ (pow_ne_zero _ hr.1.ne')

theorem tip_cont {F : ℝ → ℝ} (h : Tendsto F (𝓝[>] 0) (𝓝 (F 0)))
    (hc : ContinuousOn F (Ioc 0 1)) : ContinuousOn F (Icc 0 1) := by
  intro r hr
  rcases hr.1.eq_or_lt with h'|h'
  · subst r
    have ho : ContinuousWithinAt F (Ioi 0) 0 := h
    exact (continuousWithinAt_Ioi_iff_Ici.mp ho).mono Icc_subset_Ici_self
  exact (hc r ⟨h',hr.2⟩).mono_of_mem_nhdsWithin
    (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h')) (mem_of_superset
      self_mem_nhdsWithin Icc_subset_Iic_self))

theorem best_cont (H : normal C) : ContinuousOn (best C) (Icc 0 1) :=
  tip_cont (by simpa only [show best C 0=0 by simp [best]] using transfer_zero (by decide : 0<4) (best_tip H)) (fun _ hr => (dBest H hr).continuousAt.continuousWithinAt)

theorem tangent_cont (H : normal C) : ContinuousOn (tangent C) (Icc 0 1) :=
  tip_cont (by simpa only [show tangent C 0=0 by simp [tangent]] using transfer_zero (by decide : 0<3) (tangent_tip H)) (fun _ hr => (dTangent H hr).continuousAt.continuousWithinAt)

end UV.FreeSlope
