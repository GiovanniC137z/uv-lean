import UV.ParityAnalyticCurrent

/-! The anchored analytic function is the limit of differences
of the actual bare coefficients at the same proper-time endpoint.
No value is supplied for either coefficient at zero. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

theorem trim_limit {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0)) :
    Tendsto (fun e => ∫ t in Ioi e,f t) (𝓝[>] (0:ℝ)) (𝓝 (∫ t in Ioi 0,f t)) := by
  have ht : Tendsto (fun e => ∫ t in Ioi 0,(Ioi e).indicator f t) (𝓝[>] (0:ℝ))
      (𝓝 (∫ t in Ioi 0,f t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
      (.of_forall fun e => (hi.indicator measurableSet_Ioi).aestronglyMeasurable) ?_ hi.norm ?_
    · exact .of_forall fun _ => .of_forall fun _ => norm_indicator_le_norm_self _ _
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0<t from ht))] with e he
    exact (indicator_of_mem he f).symm
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi (le_of_lt he))]

variable {n : ℕ} (G : Covariance n) {x a : ℝ}

theorem anchor_limit (hx : 0<x) (ha : 0<a) :
    Tendsto (fun e => ((G.bare x e-G.bare a e:ℝ):ℂ)) (𝓝[>] 0)
      (𝓝 (continuation G.phase a x/((2*Real.pi^2:ℝ):ℂ))) := by
  obtain ⟨hi,he⟩ := heat_contrast G.measurable G.bound hx ha
  rw [←he,←ofReal_div]
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((trim_limit hi).div_const _)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he'
  simp only [Function.comp_apply,changeHeat,Covariance.bare,
    integral_sub (heat_cutoff G.measurable G.bound hx he').1
      (heat_cutoff G.measurable G.bound ha he').1,sub_div]

end UV.ParityFinish
