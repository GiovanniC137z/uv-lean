import UV.FreeSixth
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Integrating the reciprocal-square error gives a thirteenth-order remainder before normalization. Both relative errors in proper radius are sixth order. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.FreeSlope
open UV.FreeSlopeTip WeightedRadialCurvatureSource WeightedRadialCurvature AbsoluteContinuity

variable {C r t u : ℝ}

theorem q_order (H : normal C) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), |Q C r/r^7-1/4032|≤72*C*r^6 := by
  obtain ⟨a,ha,hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (inverse_order H)
  filter_upwards [inside,mem_nhdsGT_iff_exists_Ioc_subset.mpr
    (show ∃ b ∈ Ioi (0:ℝ),Ioc 0 b ⊆ Ioc 0 a from ⟨a,ha,subset_rfl⟩)] with r hr h
  have hp := hr.1
  have hc := H.1
  have hi := (inv_int H).mono_set (Icc_subset_Icc le_rfl hr.2)
  rw [← uIcc_of_le hp.le] at hi
  have ht := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=r)
    (f:=fun x => 1/g C x^2-x^6/576) (C:=72*C*r^12) (by
      intro x hx
      rw [uIoc_of_le hp.le] at hx
      have he : |1/g C x^2-x^6/576| ≤ 72*C*x^12 :=
        hb (show x∈Ioc 0 a from ⟨hx.1,hx.2.trans h.2⟩)
      rw [Real.norm_eq_abs]
      exact he.trans (by have := hx.1;have := hx.2;gcongr))
  rw [intervalIntegral.integral_sub hi.intervalIntegrable
    ((show Continuous (fun x : ℝ => x^6/576) by fun_prop).intervalIntegrable _ _),
    ←primitive H hr,intervalIntegral.integral_div,integral_pow,sub_zero,abs_of_pos hp,
    Real.norm_eq_abs] at ht
  norm_num at ht
  rw [show Q C r/r^7-1/4032=(Q C r-r^7/7/576)/r^7 by field_simp;ring,
    abs_div,abs_of_pos (by positivity : 0<r^7),div_le_iff₀ (by positivity)]
  linarith only [ht]

theorem best_order (H : normal C) : ∀ᶠ r in 𝓝[>] (0:ℝ),
    |best C r/r^4-√C/56|≤(3*√C*37*72*C)*r^6 := by
  filter_upwards [inside,q_order H,g_order H,(g_tip H).eventually
    (Icc_mem_nhds (by norm_num : (0:ℝ)<24) (by norm_num : (24:ℝ)<36))]
    with r hr hq hg hn
  have hp := hr.1
  have hc := H.1
  have he : best C r/r^4-√C/56=3*√C*
      ((r^3*g C r)*(Q C r/r^7-1/4032)+(r^3*g C r-24)*(1/4032)) := by
    rw [best,if_neg hp.ne']
    field_simp
    ring
  rw [he,abs_mul,abs_of_pos (by positivity : 0<3*√C)]
  have ht : |r^3*g C r|≤36 := by rw [abs_of_nonneg hn.1];exact hn.2
  have hb := abs_add_le ((r^3*g C r)*(Q C r/r^7-1/4032)) ((r^3*g C r-24)*(1/4032))
  rw [abs_mul,abs_mul (r^3*g C r-24)] at hb
  have hn' := hb.trans (add_le_add
    (mul_le_mul ht hq (abs_nonneg (Q C r/r^7-1/4032)) (by norm_num : (0:ℝ)≤36))
    (mul_le_mul hg (by norm_num : |(1:ℝ)/4032|≤1) (abs_nonneg _) (by positivity : 0≤72*C*r^6)))
  exact (mul_le_mul_of_nonneg_left hn' (by positivity : 0≤3*√C)).trans_eq (by ring)

open Asymptotics

theorem sixth_order (H : normal C) :
    (fun r => r^3*g C r/24-1) =O[𝓝[>] 0] (fun r => r^6) ∧
    (fun r => best C r/((√C/56)*r^4)-1) =O[𝓝[>] 0] (fun r => r^6) := by
  have hc := H.1
  constructor
  · apply IsBigO.of_bound (72*C/24)
    filter_upwards [g_order H] with r hr
    rw [Real.norm_eq_abs,show r^3*g C r/24-1=(r^3*g C r-24)/24 by ring,abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<24),Real.norm_of_nonneg (by positivity : 0≤r^6)]
    exact (div_le_div_of_nonneg_right hr (by norm_num : (0:ℝ)≤24)).trans_eq (by ring)
  apply IsBigO.of_bound ((3*√C*37*72*C)/(√C/56))
  filter_upwards [best_order H,inside] with r hh hr
  have hp := hr.1
  rw [Real.norm_eq_abs,show best C r/(√C/56*r^4)-1=(best C r/r^4-√C/56)/(√C/56)
    by field_simp,abs_div,abs_of_pos (by positivity : 0<√C/56),
    Real.norm_of_nonneg (by positivity : 0≤r^6)]
  exact (div_le_div_of_nonneg_right hh (by positivity : 0≤√C/56)).trans_eq (by ring)

end UV.FreeSlope
