import UV.FreeTipField

/-! Removable endpoints of the action density and primitive. The latter is the literal integral in the formula for the optimizer. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.FreeSlope
open UV.FreeSlopeTip WeightedRadialCurvatureSource WeightedRadialCurvature AbsoluteContinuity

variable {C r t u : ℝ}

theorem removable {F : ℝ → ℝ} (hc : ContinuousOn F (Ioc 0 1)) {L : ℝ}
    (hl : Tendsto F (𝓝[>] 0) (𝓝 L)) : IntegrableOn F (Icc 0 1) := by
  let A := fun r : ℝ => if r=0 then L else F r
  have he : EqOn A F (Ioc 0 1) := fun _ h => if_neg h.1.ne'
  have h0 : Tendsto A (𝓝[>] 0) (𝓝 (A 0)) := by
    rw [show A 0=L by simp [A]]
    exact hl.congr' (inside.mono fun _ hr => (he hr).symm)
  have hi : IntegrableOn A (Icc 0 1) volume := (tip_cont h0 (hc.congr he)).integrableOn_Icc
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  exact (hi.mono_set Ioc_subset_Icc_self).congr_fun he measurableSet_Ioc

theorem inv_int (H : normal C) :
    IntegrableOn (fun r => 1/g C r^2) (Icc (0:ℝ) 1) := by
  have ht := (at_zero.pow 6).div ((g_tip H).pow 2) (by norm_num)
  rw [zero_pow (by decide : 6≠0),zero_div] at ht
  have hc : ContinuousOn (g C) (Ioc 0 1) := fun _ hr => (dg H hr).continuousAt.continuousWithinAt
  refine removable (continuousOn_const.div (hc.pow 2)
    (fun _ hr => pow_ne_zero _ (g_pos H hr).ne')) (L:=0) (ht.congr' ?_)
  filter_upwards [inside] with r hr
  have hp := hr.1
  have hg := g_pos H hr
  simp only [Pi.div_apply]
  field_simp

theorem primitive (H : normal C) (hr : r∈Ioc (0:ℝ) 1) :
    Q C r=∫ s in (0:ℝ)..r,1/g C s^2 := by
  have hi := (inv_int H).mono_set (Icc_subset_Icc le_rfl hr.2)
  rw [← uIcc_of_le hr.1.le] at hi
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr.1
    (fun y hy => dQ H ⟨hy.1,hy.2.le.trans hr.2⟩) hi.intervalIntegrable
    (q_zero H) ((dQ H hr).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rwa [sub_zero,eq_comm] at he

theorem best_display (H : normal C) (hr : r∈Ioc (0:ℝ) 1) :
    best C r=3*√C*g C r*(∫ s in (0:ℝ)..r,1/g C s^2) := by
  rw [best,if_neg hr.1.ne',primitive H hr]

theorem best_pos (H : normal C) (hr : r∈Ioc (0:ℝ) 1) : 0 < best C r := by
  have h := g_pos H hr
  have hC := H.1
  rw [best_display H hr,intervalIntegral.integral_of_le hr.1.le]
  apply mul_pos (by positivity)
  have hp (s : ℝ) (hs : s∈Ioc 0 r) : 0<1/g C s^2 := by
    have := g_pos H ⟨hs.1,hs.2.trans hr.2⟩
    positivity
  have hi := (inv_int H).mono_set
    ((Ioc_subset_Icc_self (a:=(0:ℝ)) (b:=r)).trans (Icc_subset_Icc le_rfl hr.2))
  apply (integral_pos_iff_support_of_nonneg_ae _ hi).mpr
  · refine lt_of_lt_of_le ?_ (measure_mono
      (show Ioc (0:ℝ) r ⊆ Function.support (fun s => 1/g C s^2) from
        fun s hs => (hp s hs).ne'))
    simp [Real.volume_Ioc,hr.1]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (hp s hs).le

end UV.FreeSlope
