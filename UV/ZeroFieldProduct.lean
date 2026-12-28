import UV.ZeroFieldCanonical
import UV.ZeroFieldExpansion

/-! Full unweighted trace in the constant positive diffusivity case.
The time limit and the local field expansion use the very same trace. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology InnerProductSpace
namespace UV.HorizontalField

variable {κ t : ℝ}

def measuredLoss (κ b t : ℝ) :=
  ∑' i,(⟪modes i,productLoss t κ b (modes i)⟫_ℂ).re

theorem free_multiplicity_continuous :
    ContinuousOn (fun t => periodicTrace shiftBasis t 0) (Ioi 0) := by
  intro t ht
  have hp : 0<t := ht
  let f := fun (i : ModeIndex) (s : ℝ) => exp (-s*modeRate i)
  have hc : ContinuousOn (fun s => ∑' i,f i s) (Ioi (t/2)) := by
    apply continuousOn_tsum (fun i => by unfold f;fun_prop)
      (canonical_trace (half_pos hp)).summable
    intro i x hx
    rw [Real.norm_of_nonneg (exp_nonneg _)]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt hx))
      (modeRate_pos i).le)
  have hv : ContinuousOn (fun s => periodicTrace shiftBasis s 0) (Ioi (t/2)) :=
    hc.congr fun _ hs => (canonical_trace ((half_pos hp).trans hs)).tsum_eq.symm
  exact (hv.continuousAt (Ioi_mem_nhds (half_lt_self hp))).continuousWithinAt

theorem product_short_time (hk : 0<κ) (b : ℝ) :
    Tendsto (fun t => t*measuredLoss κ b t) (𝓝[>] 0) (𝓝 (b^2/(60*(4*π)^2))) := by
  have hm : Tendsto (fun t : ℝ => κ*t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero] using
        (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul κ
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos hk ht
  have h := ((small_clock_loss b).comp hm).mul (multiplicity shiftBasis)
  rw [show scalarMagneticQuadratic*b^2*(1/10)=b^2/(60*(4*π)^2) by
    unfold scalarMagneticQuadratic;ring] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [measuredLoss,(product_trace ht κ b).tsum_eq,Function.comp_apply]
  ring

def traceCoeff (κ : ℝ) (k : ℕ) (t : ℝ) :=
  analyticLoss.coeff k*(κ*t)^k*periodicTrace shiftBasis t 0

theorem product_series (hk : 0<κ) (ht : 0<t) :
    ∀ᶠ b : ℝ in 𝓝 0,HasSum (fun k => b^(k+2)*traceCoeff κ k t)
      (measuredLoss κ b t) := by
  have hc : Continuous (fun b : ℝ => |b*(κ*t)|) := by fun_prop
  filter_upwards [(hc.tendsto 0).eventually
    (gt_mem_nhds (by simpa using analyticLoss.pos : |(0:ℝ)*(κ*t)|<analyticLoss.radius))] with b hb
  rw [measuredLoss,(product_trace ht κ b).tsum_eq]
  simpa only [traceCoeff,mul_assoc] using
    (analyticLoss.evaluate (mul_pos hk ht) hb).mul_right (periodicTrace shiftBasis t 0)

theorem product_higher_orders (hk : 0<κ) :
    ∃ T : ℝ,0<T ∧ ∀ k : ℕ,2≤k →
      IntegrableOn (fun t => traceCoeff κ k t/t) (Ioo 0 T) := by
  obtain ⟨D,hD,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((multiplicity shiftBasis).eventually (gt_mem_nhds (by norm_num : (1:ℝ)/10<1)))
  let T := min D 1
  refine ⟨T,lt_min hD zero_lt_one,fun k hk' => ?_⟩
  have hc : ContinuousOn (fun t => traceCoeff κ k t/t) (Ioo 0 T) := by
    exact (((continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).pow k)).mul
      (free_multiplicity_continuous.mono Ioo_subset_Ioi_self)).div continuousOn_id
        (fun _ ht => ne_of_gt ht.1))
  apply (integrable_const (|analyticLoss.coeff k| * κ^k) (μ:=volume.restrict (Ioo 0 T))).mono'
    (hc.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hp := hu.1
  have hT : u≤1 := hu.2.le.trans (min_le_right _ _)
  have hb : u*periodicTrace shiftBasis u 0<1 :=
    h ⟨hp,hu.2.trans_le (min_le_left _ _)⟩
  have hn : 0≤periodicTrace shiftBasis u 0 := by
    rw [←(canonical_trace hp).tsum_eq]
    exact tsum_nonneg fun _ => exp_nonneg _
  change ‖traceCoeff κ k u/u‖≤_
  rw [traceCoeff,Real.norm_eq_abs,abs_div,abs_mul,abs_mul,
    abs_of_nonneg hn,abs_of_pos (pow_pos (mul_pos hk hp) k),abs_of_pos hp,mul_pow]
  rw [div_le_iff₀ hp]
  have he : u^k*periodicTrace shiftBasis u 0≤u := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le hT hk') hn).trans
    rw [sq,mul_assoc]
    exact mul_le_of_le_one_right hp.le hb.le
  apply le_trans _ (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ |analyticLoss.coeff k| * κ^k))
  exact le_of_eq (by ring)

end UV.HorizontalField
