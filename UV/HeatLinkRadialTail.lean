import UV.HeatLinkDepthThreshold

/-! Integrated short-lapse tail after any inverse-power graph cost,
with the ground coefficient retained up to an arbitrary strict margin. -/

noncomputable section
open Real Set Filter MeasureTheory UV.HeatLinkGround
open scoped Topology
namespace UV.HeatLinkDeterminant

theorem charged_lapse_tail (b : NormalReciprocalBasis) {m α d q E : ℝ}
    (hm : 0<m) (hα : 0<α) (hd : 1<d) (hq : 0<q) (u g : ℝ → ℝ)
    (huc : ContinuousOn u (Icc 0 1)) (hz : u 0=0) (hp : ∀ r ∈ Ioo 0 1, 0<u r)
    (hu : ∀ r ∈ Ioo 0 1, HasDerivAt u (g r) r)
    (hg : ∀ r ∈ Ioo 0 1, HasDerivAt g ((potential d q r-E)*u r) r)
    (h : 2*α<d-1) {N c : ℝ} (hN : 0≤N) (hc : 0<c) (hmargin : c<2*q/(d-1)) :
    ∃ B : ℝ, 0<B ∧ IntegrableOn (tiltedDensity b m α N u) (Ioc 0 1) ∧
      ∀ η : ℝ, 0<η → η≤1 →
        (∫ r in Ioc (0:ℝ) 1 ∩ {r | r^α<η}, tiltedDensity b m α N u r) ≤ B*exp (-c*η^(-(d-1)/α)) := by
  let f := tiltedDensity b m α N u
  let p := d-1
  have hp₀ : 0<p := sub_pos.mpr hd
  obtain ⟨B,hB,he⟩ := (free_normalization_threshold b hm hα hd hq u g huc hz hp hu hg).2 h N c hmargin
  obtain ⟨δ,hδ,hbound⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  let s := min δ 1
  have hs : 0<s := lt_min hδ zero_lt_one
  have hs₁ : s≤1 := min_le_right ..
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_isMaxOn (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by norm_num⟩) (huc.pow 2)
  let L := exp (powerLog b m α s-N*log s+c*s^(-p))
  let C := max B ((u D)^2*L)
  have hC : 0<C := hB.trans_le (le_max_left ..)
  have hglobal (r : ℝ) (hr : r∈Ioc 0 1) : f r ≤ C*exp (-c*r^(-p)) := by
    by_cases hrδ : r≤s
    · apply (hbound ⟨hr.1,hrδ.trans (min_le_left ..)⟩).trans
      exact mul_le_mul_of_nonneg_right (le_max_left ..) (exp_pos _).le
    · have hsr := (lt_of_not_ge hrδ).le
      have hlog : powerLog b m α r ≤ powerLog b m α s := by
        simp only [powerLog,radialVacuumLog_eq b hm zero_lt_one (rpow_pos_of_pos hr.1 α),
          radialVacuumLog_eq b hm zero_lt_one (rpow_pos_of_pos hs α),one_mul]
        exact freeLog_antitone b hm (sqrt_pos.mpr (rpow_pos_of_pos hs α))
          (sqrt_le_sqrt (rpow_le_rpow hs.le hsr hα.le))
      have hpow := rpow_le_rpow_of_nonpos hs hsr (neg_nonpos.mpr hp₀.le)
      have hh : exp (powerLog b m α r-N*log r) ≤ L*exp (-c*r^(-p)) := by
        rw [show L=exp _ from rfl,←exp_add]
        apply exp_le_exp.mpr
        linarith only [hlog,mul_le_mul_of_nonneg_left (log_le_log hs hsr) hN,mul_le_mul_of_nonneg_left hpow hc.le]
      have hmax : u r^2 ≤ u D^2 := hD.2 ⟨hr.1.le,hr.2⟩
      calc
        _ ≤ u D^2*(L*exp (-c*r^(-p))) := mul_le_mul hmax hh (exp_pos _).le (sq_nonneg _)
        _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le
  have hmQ : Measurable (powerLog b m α) := (radialVacuumLog_measurable b m 1).comp (measurable_id.pow_const α)
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ioc 0 1)) :=
    (((huc.pow 2).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
      (Real.measurable_exp.comp (hmQ.sub (measurable_const.mul Real.measurable_log))).aestronglyMeasurable
  have hf (r : ℝ) : 0≤f r := mul_nonneg (sq_nonneg _) (exp_pos _).le
  have hi : IntegrableOn f (Ioc 0 1) := by
    apply (integrableOn_const (s := Ioc (0:ℝ) 1) (μ := volume) (C := C) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' hmeas
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (hf r)]
    exact (hglobal r hr).trans (mul_le_of_le_one_right hC.le (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (rpow_nonneg hr.1.le _))))
  refine ⟨C,hC,hi,fun η hη _ => ?_⟩
  let S := Ioc (0:ℝ) 1 ∩ {r | r^α<η}
  have hS : MeasurableSet S := measurableSet_Ioc.inter (measurableSet_lt (measurable_id.pow_const α) measurable_const)
  have hfact (r : ℝ) (hr : r∈S) : η^(-p/α) ≤ r^(-p) := by
    have hpow := rpow_le_rpow_of_nonpos (rpow_pos_of_pos hr.1.1 α) hr.2.le (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp₀.le) hα.le)
    rwa [←rpow_mul hr.1.1.le,show α*(-p/α) = -p by field_simp] at hpow
  change (∫ r in S, f r) ≤ _
  calc
    _ ≤ ∫ _ in S, C*exp (-c*η^(-p/α)) := by
      apply setIntegral_mono_on (hi.mono_set inter_subset_left) (integrableOn_const (measure_ne_top_of_subset inter_subset_left (measure_Ioc_lt_top.ne))) hS
      intro r hr
      exact (hglobal r hr.1).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hfact r hr) (neg_nonpos.mpr hc.le))) hC.le)
    _ ≤ _ := by
      rw [setIntegral_const,smul_eq_mul]
      have hmeasure : volume.real S ≤ 1 := by
        have hsub : S ⊆ Ioc (0:ℝ) 1 := inter_subset_left
        simpa using measureReal_mono hsub (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top : volume (Ioc (0:ℝ) 1) ≠ ⊤)
      exact mul_le_of_le_one_left (mul_nonneg hC.le (exp_pos _).le) hmeasure

end UV.HeatLinkDeterminant
