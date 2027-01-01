import UV.HarmonicExitCut

/-! The signed harmonic trace as a distribution on the full positive ray. -/
noncomputable section
namespace UV.HarmonicExit
open MeasureTheory Set Real Filter
open scoped Topology

/-- Full-ray distributional mass derivative. This works even for a bounded
test that does not vanish at infinity. No global integrability or sign of
its derivative is required. -/
theorem trace_distribution {a : ℝ} (ha : 0<a) {C loss : ℝ → ℝ}
    (hc : ContinuousOn C (Ici 0))
    (hd : ∀ v > 0, HasDerivAt (fun t => -C t) (loss v) v)
    (hi : ∀ U > 0, IntervalIntegrable loss volume 0 U)
    {B : ℝ} (hb : ∀ v ≥ 0, |C v| ≤ B) :
    IntegrableOn (fun v => exitDensity a v * C v) (Ioi a) ∧
    Tendsto (fun U => closedCut a U loss) atTop
      (𝓝 (C 0 - ∫ v in Ioi a, exitDensity a v * C v)) := by
  have ie : IntegrableOn (exitDensity a) (Ioi a) := by
    by_contra bad
    have e := exit_probability ha le_rfl
    rw [integral_undef bad,div_self (by positivity)] at e
    exact zero_ne_one e
  have ic : IntegrableOn (fun v => exitDensity a v * C v) (Ioi a) := by
    have hm := (hc.mono (show Ioi a ⊆ Ici 0 from fun _ h => (ha.trans h).le)).aestronglyMeasurable (μ:=volume)
      measurableSet_Ioi
    refine (ie.integrable.mul_const B).mono' (ie.integrable.aestronglyMeasurable.mul hm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hp := ha.trans hv
    have hn : 0 ≤ exitDensity a v := by unfold exitDensity; positivity
    rw [norm_mul,Real.norm_of_nonneg hn,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb v hp.le) hn
  refine ⟨ic,?_⟩
  have hb' : IsBoundedUnder (· ≤ ·) atTop (norm ∘ C) := by
    refine ⟨B,?_⟩
    change ∀ᶠ v in atTop, ‖C v‖ ≤ B
    simpa only [Real.norm_eq_abs] using (eventually_ge_atTop 0).mono hb
  have ht : Tendsto (fun U : ℝ => a^2/U^2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.pow 2).const_mul (a^2)
  have hg := intervalIntegral_tendsto_integral_Ioi a ic tendsto_id
  have hz := (tendsto_const_nhds (x:=C 0) |>.sub hg).sub (ht.zero_mul_isBoundedUnder_le hb')
  rw [sub_zero] at hz
  apply hz.congr'
  filter_upwards [eventually_gt_atTop a] with U hU
  have hu := ha.trans hU
  have hc' : ContinuousOn C (Icc 0 U) := hc.mono Icc_subset_Ici_self
  have he := cut_identity (C:=fun t => C t - C U) (loss:=loss) ha hu
    (hc'.sub continuousOn_const) (sub_self _)
    (fun v hv => by
      simpa only [sub_eq_add_neg,neg_add_rev,neg_neg,add_comm] using (hd v hv.1).add_const (C U))
    (hi U hu)
  rw [if_pos hU] at he
  have hs := intervalIntegrable_iff_integrableOn_Ioc_of_le hU.le |>.mpr
    (ie.mono_set (Ioc_subset_Ioi_self (a:=a) (b:=U)))
  have ht' := intervalIntegrable_iff_integrableOn_Ioc_of_le hU.le |>.mpr
    (ic.mono_set (Ioc_subset_Ioi_self (a:=a) (b:=U)))
  have split := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (ie.mono_set (Ioc_subset_Ioi_self (a:=a) (b:=U))) (ie.mono_set (Ioi_subset_Ioi hU.le))
  rw [Ioc_union_Ioi_eq_Ioi hU.le,exit_probability ha le_rfl,exit_probability ha hU.le,
      div_self (by positivity),← intervalIntegral.integral_of_le hU.le] at split
  simp_rw [mul_sub] at he
  rw [intervalIntegral.integral_sub ht' (hs.mul_const (C U)),intervalIntegral.integral_mul_const,
    show (∫ v in a..U, exitDensity a v) = 1 - a^2/U^2 by linarith] at he
  rw [he]
  dsimp
  ring
end UV.HarmonicExit
