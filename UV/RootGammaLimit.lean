import UV.RootGammaRatio

/-! The large-threshold Gamma equivalence, with its full constant. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace UV.RootVisits

theorem gamma_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun z : ℝ => upperIncompleteGamma a z / (z^(a-1)*exp (-z))) atTop (𝓝 1) := by
  have i := (gamma_translate ha zero_lt_one).1
  have j := integrableOn_exp_neg_Ioi 0
  have h : Tendsto (ratio a) atTop (𝓝 (∫ u in Ioi (0:ℝ), exp (-u))) := by
    refine tendsto_integral_filter_of_dominated_convergence (F:=translated a)
      (fun u => translated a 1 u + exp (-u)) ?_ ?_ (i.add j) ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz using
        (gamma_translate ha hz).1.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with z hz
      filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with u hu
      rw [norm_of_nonneg (translated_pos (zero_lt_one.trans_le hz) hu a).le]
      exact (gamma_compare zero_lt_one hz hu a).2
    filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with u hu
    have g : Tendsto (fun z => u/z) atTop (𝓝 0) := (tendsto_const_nhds (x:=u)).div_atTop tendsto_id
    have b := (g.const_add 1).rpow_const (p:=a-1) (Or.inl (by norm_num))
    simpa only [translated,add_zero,one_rpow,one_mul] using b.mul_const (exp (-u))
  rw [integral_exp_neg_Ioi,neg_zero,exp_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  rw [(gamma_translate ha hz).2,mul_div_cancel_left₀ _ (by positivity)]

theorem gamma_measurable (a : ℝ) : Measurable (upperIncompleteGamma a) := by
  have e : upperIncompleteGamma a = fun z => ∫ x : ℝ, if z < x then x^(a-1)*exp (-x) else 0 := by
    funext z
    rw [upperIncompleteGamma,←integral_indicator measurableSet_Ioi]
    rfl
  rw [e]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right' (f:=fun p : ℝ × ℝ =>
    if p.1 < p.2 then p.2^(a-1)*exp (-p.2) else 0)
  exact (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    (by fun_prop) measurable_const).stronglyMeasurable

end UV.RootVisits
