import UV.HeatLinkDepthCompetition
import UV.HeatLinkGroundComparison
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact criterion for the common free normalization. At equality the
cubic logarithm in the full determinant overwhelms the ground-state
exponential. In the convergent range a strict fraction of the ground
exponent remains after every finite inverse-power insertion. -/

noncomputable section
open Real Set Filter MeasureTheory UV.HeatLinkGround
open scoped Topology
namespace UV.HeatLinkDeterminant

def tiltedDensity (b : NormalReciprocalBasis) (m α N : ℝ) (u : ℝ → ℝ) (r : ℝ) :=
  u r^2*exp (powerLog b m α r-N*log r)

private theorem vanishing_log {p : ℝ} (hp : 0<p) (d a : ℝ) :
    Tendsto (fun r : ℝ => r^p*(d*log r+a)) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hz : Tendsto (fun r : ℝ => r^p) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_rpow hp.ne'] using (continuous_rpow_const hp.le).continuousAt.tendsto.comp hid
  have H := ((tendsto_log_mul_rpow_nhdsGT_zero hp).const_mul d).add (hz.mul_const a)
  simpa only [mul_zero,zero_mul,zero_add] using H.congr (fun r => by ring)

private theorem combined_upper (b : NormalReciprocalBasis) {m α p d A v N c : ℝ}
    (hm : 0<m) (hα : 0<α) (hp : 2*α<p) (hc : c<A) (u : ℝ → ℝ)
    (hb : ∀ᶠ r in 𝓝[>] (0:ℝ), u r^2 ≤ v*(r^d*exp (-A*r^(-p)))) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), tiltedDensity b m α N u r ≤ v*exp (-c*r^(-p)) := by
  have hp₀ : 0<p := by linarith
  have H := (power_log_subcritical b hm hα hp).add (vanishing_log hp₀ (d-N) 0)
  simp only [add_zero] at H
  filter_upwards [hb,self_mem_nhdsWithin,H.eventually_lt_const (sub_pos.mpr hc)] with r hr (hpos : r∈Ioi 0) h
  have hz := rpow_pos_of_pos hpos p
  have hpre : powerLog b m α r+(d-N)*log r ≤ (A-c)/r^p := by
    apply (le_div_iff₀ hz).mpr
    linarith only [h]
  have hex : (log r*d + -A*r^(-p)) + (powerLog b m α r-N*log r) ≤ -c*r^(-p) := by
    rw [rpow_neg hpos.le]
    rw [div_eq_mul_inv] at hpre
    linarith only [hpre]
  have h := mul_le_mul_of_nonneg_right hr (exp_pos (powerLog b m α r-N*log r)).le
  rw [rpow_def_of_pos hpos,mul_assoc v,←exp_add,←exp_add] at h
  have hv : 0≤v := by
    by_contra! hneg
    exact (not_lt_of_ge (sq_nonneg _) (hr.trans_lt (mul_neg_of_neg_of_pos hneg (mul_pos (rpow_pos_of_pos hpos _) (exp_pos _)))))
  exact h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hex) hv)

private theorem combined_lower (b : NormalReciprocalBasis) {m α p d A a : ℝ}
    (hm : 0<m) (hα : 0<α) (hp : 0<p) (hcrit : p≤2*α) (ha : 0<a) (u : ℝ → ℝ)
    (hb : ∀ᶠ r in 𝓝[>] (0:ℝ), a*(r^d*exp (-A*r^(-p))) ≤ u r^2) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), r^(-1:ℝ) ≤ tiltedDensity b m α 0 u r := by
  have H := power_log_critical_or_above b hm hα hcrit
  have hsmall := (vanishing_log hp (d+1) (log a)).eventually_const_lt (by norm_num : (-1:ℝ)<0)
  filter_upwards [hb,self_mem_nhdsWithin,H.eventually_ge_atTop (A+1),hsmall] with r hr (hpos : r∈Ioi 0) h h'
  have hz := rpow_pos_of_pos hpos p
  have hpre : A/r^p ≤ powerLog b m α r + (d+1)*log r + log a := by
    apply (div_le_iff₀ hz).mpr
    linarith only [h,h']
  have hex : -(log r) ≤ log a + (log r*d + -A*r^(-p)) + powerLog b m α r := by
    rw [rpow_neg hpos.le]
    rw [div_eq_mul_inv] at hpre
    linarith only [hpre]
  have hmul := mul_le_mul_of_nonneg_right hr (exp_pos (powerLog b m α r)).le
  calc
    _ = exp (-log r) := by rw [rpow_def_of_pos hpos]; congr 1; ring
    _ ≤ _ := exp_le_exp.mpr hex
    _ = a*(r^d*exp (-A*r^(-p)))*exp (powerLog b m α r) := by
      rw [exp_add,exp_add,exp_add,exp_log ha,←rpow_def_of_pos hpos]
    _ ≤ _ := by simpa only [tiltedDensity,zero_mul,sub_zero] using hmul

theorem free_normalization_threshold (b : NormalReciprocalBasis) {m α d q E : ℝ}
    (hm : 0<m) (hα : 0<α) (hd : 1<d) (hq : 0<q) (u g : ℝ → ℝ)
    (huc : ContinuousOn u (Icc 0 1)) (hz : u 0=0) (hp : ∀ r ∈ Ioo 0 1, 0<u r)
    (hu : ∀ r ∈ Ioo 0 1, HasDerivAt u (g r) r)
    (hg : ∀ r ∈ Ioo 0 1, HasDerivAt g ((potential d q r-E)*u r) r) :
    (IntegrableOn (tiltedDensity b m α 0 u) (Ioc 0 1) ↔ 2*α<d-1) ∧
    (2*α<d-1 → ∀ N c : ℝ, c<2*q/(d-1) →
      ∃ B : ℝ, 0<B ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
        tiltedDensity b m α N u r ≤ B*exp (-c*r^(-(d-1)))) := by
  obtain ⟨a,v,ha,hv,H⟩ := angular_ground_density hd hq u g huc hz hp hu hg
  have hupper (h : 2*α<d-1) (N c : ℝ) (hc : c<2*q/(d-1)) :=
    combined_upper b hm hα h hc (N := N) u (H.mono fun _ hr => hr.2)
  refine ⟨⟨fun hi => ?_,fun h => ?_⟩,fun h N c hc => ⟨v,hv,hupper h N c hc⟩⟩
  · by_contra! h
    have hbad := combined_lower b hm hα (sub_pos.mpr hd) h ha u (H.mono fun _ hr => hr.1)
    obtain ⟨δ,hδ,hbound⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hbad
    let s := min δ 1
    have hs : 0<s := lt_min hδ zero_lt_one
    have hh := hi.mono_set (Ioc_subset_Ioc_right (min_le_right δ 1))
    have hinv : IntegrableOn (fun r : ℝ => r^(-1:ℝ)) (Ioc 0 s) := by
      apply hh.mono' (by fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_of_nonneg (rpow_nonneg hr.1.le _)]
      exact hbound ⟨hr.1,hr.2.trans (min_le_left ..)⟩
    exact (lt_irrefl (-1:ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff hs).mp (hinv.mono_set Ioo_subset_Ioc_self))
  · have hA : 0<2*q/(d-1) := div_pos (by positivity) (sub_pos.mpr hd)
    obtain ⟨δ,hδ,hbound⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hupper h 0 0 hA)
    let s := min δ 1
    have hs : 0<s := lt_min hδ zero_lt_one
    have hmQ : Measurable (powerLog b m α) := (radialVacuumLog_measurable b m 1).comp (measurable_id.pow_const α)
    have hmeas : AEStronglyMeasurable (tiltedDensity b m α 0 u) (volume.restrict (Ioc 0 1)) := by
      change AEStronglyMeasurable (fun r => u r^2*exp (powerLog b m α r-0*log r)) _
      simp only [zero_mul,sub_zero]
      exact ((((huc.pow 2).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul (Real.measurable_exp.comp hmQ).aestronglyMeasurable)
    have huI : IntegrableOn (fun r => u r^2) (Ioc 0 1) := (huc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hbound' : ∀ r ∈ Ioc 0 1, tiltedDensity b m α 0 u r ≤ v + exp (powerLog b m α s)*u r^2 := by
      intro r hr
      by_cases hsmall : r≤s
      · have hh := hbound (show r∈Ioc 0 δ from ⟨hr.1,hsmall.trans (min_le_left ..)⟩)
        simp only [neg_zero,zero_mul,exp_zero,mul_one] at hh
        exact hh.trans (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (sq_nonneg _)))
      · have hsr := (lt_of_not_ge hsmall).le
        have he : powerLog b m α r ≤ powerLog b m α s := by
          simp only [powerLog,radialVacuumLog_eq b hm zero_lt_one (rpow_pos_of_pos hr.1 α),
            radialVacuumLog_eq b hm zero_lt_one (rpow_pos_of_pos hs α),one_mul]
          exact freeLog_antitone b hm (sqrt_pos.mpr (rpow_pos_of_pos hs α))
            (sqrt_le_sqrt (rpow_le_rpow hs.le hsr hα.le))
        simpa only [tiltedDensity,zero_mul,sub_zero,mul_comm (u r^2)] using
          (mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) (sq_nonneg (u r))).trans
            (le_add_of_nonneg_left hv.le)
    apply (integrableOn_const (s := Ioc (0:ℝ) 1) (μ := volume) (C := v) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).add
      (huI.const_mul (exp (powerLog b m α s))) |>.mono' hmeas
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le : 0≤tiltedDensity b m α 0 u r)).le.trans (hbound' r hr)

end UV.HeatLinkDeterminant
