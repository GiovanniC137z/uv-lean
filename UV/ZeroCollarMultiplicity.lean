import UV.ZeroCollarArea
import UV.ZeroCollarEnvelope
import UV.ZeroCollarHolonomy

/-! Absolute trace at zero holonomy. The interpolation estimate permits the entire angular sum and proves the leading law with a quantitative remainder. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

open UV.ContinueNormalHolonomy

variable {s : ℝ} (S : Family)

theorem error_sum (hs : 0<s) (hu : s≤1) :
    s^3*|angular (heat S (s^8)) 0-angular (fun x => proxy x (s^8)) 0| ≤
      10*normalTheta (s^8/2) 0 := by
  have ht : 0<s^8 := by positivity
  have hf := heat_summable S ht 0
  have hg := proxy_summable ht 0
  have hk := (gaussian_shift (half_pos ht) 0).mul_left 10
  rw [angular,angular,←hf.tsum_sub hg,←Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hf.sub hg).norm)
    (pow_nonneg hs.le 3)).trans
  rw [normalTheta,←tsum_mul_left,←tsum_mul_left]
  apply Summable.tsum_le_tsum _ ((hf.sub hg).norm.mul_left (s^3)) hk
  intro j
  rw [Real.norm_eq_abs]
  exact envelope S hs hu (sq_nonneg _)

theorem multiplicity_error (hs : 0<s) (hu : s≤1) :
    |s^8*angular (heat S (s^8)) 0-1/10| ≤
      10*(1+√(2*π))*s+s^4 := by
  apply (abs_sub_le _ (s^8*angular (fun x => proxy x (s^8)) 0) _).trans
  apply add_le_add _ (model_multiplicity hs)
  rw [←mul_sub,abs_mul,abs_of_pos (pow_pos hs 8)]
  have h := mul_le_mul_of_nonneg_left (error_sum S hs hu) (pow_nonneg hs.le 5)
  have hg := mul_le_mul_of_nonneg_left (theta_budget hs hu) (by positivity : 0≤10*s)
  linarith only [h,hg]

theorem scaled_multiplicity :
    Tendsto (fun s : ℝ => s^8*angular (heat S (s^8)) 0) (𝓝[>] 0) (𝓝 (1/10)) := by
  have hz : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := (hz.const_mul (10*(1+√(2*π)))).add (hz.pow 4)
  simp only [mul_zero,zero_pow (by decide : (4:ℕ)≠0),add_zero] at ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,ht.eventually (gt_mem_nhds hε)] with s hs h
  rw [Real.dist_eq]
  exact (multiplicity_error S hs.1 hs.2.le).trans_lt h

theorem multiplicity (B : Channels) :
    Tendsto (fun t : ℝ => t*periodicTrace B t 0) (𝓝[>] 0) (𝓝 (1/10)) := by
  apply ((scaled_multiplicity radialFamily).comp root_time).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0<t := ht
  simp only [Function.comp_apply,←Real.rpow_mul_natCast hp.le,
    show (1/8:ℝ)*(8:ℕ)=1 by norm_num,Real.rpow_one,periodic_eq B hp]

end UV.QuarticTrace