import UV.RelativePairTail
import UV.ParityFinish

/-! A logarithmic Abelian theorem on a half-line and its application to the
straight-chord pair state. No assumption of uniformity in the depth. -/
noncomputable section
open Set Real Filter MeasureTheory
open scoped Topology
namespace UV.RelativePair

def weight (X s : ℝ) := s⁻¹ - (X+s)⁻¹

theorem weight_nonneg {X s : ℝ} (hX : 0<X) (hs : 0<s) : 0 ≤ weight X s :=
  sub_nonneg.mpr (inv_anti₀ hs (by linarith))

theorem mass {X b : ℝ} (hX : 0<X) (hb : 0<b) :
    IntegrableOn (weight X) (Ioi b) ∧
    (∫ s in Ioi b, weight X s) = log (X+b)-log b := by
  let g := fun v => log v-log (X+v)
  have hd (v) (hv : v ∈ Ici b) : HasDerivAt g (weight X v) v := by
    have h : 0 < v := hb.trans_le hv
    simpa [g,weight,one_div] using (((hasDerivAt_id v).log h.ne').sub
      (((hasDerivAt_id v).const_add X).log (by positivity : X+v ≠ 0)))
  have hden : Tendsto (fun v : ℝ => X+v) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have hlim : Tendsto (fun v : ℝ => 1-X/(X+v)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := X)).div_atTop hden)
  have hg : Tendsto g atTop (𝓝 0) := by
    have hh := hlim.log one_ne_zero
    rw [log_one] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
    dsimp only [g]
    rw [←log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd
    (fun _ hv => weight_nonneg hX (hb.trans hv)) hg
  refine ⟨hi,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hg]
  unfold g
  ring

theorem mass_limit {b q : ℝ} (hb : 0<b) (hq : 0<q) :
    Tendsto (fun X => (log (X+b)-log b)/log (X/q)) atTop (𝓝 1) := by
  have h : Tendsto (fun X : ℝ => 1+b/X) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := b)).div_atTop tendsto_id)
  have hlog := tendsto_log_atTop.comp (tendsto_id.atTop_div_const hq)
  have t := (((h.log one_ne_zero).add_const (log q)).sub_const (log b)).div_atTop hlog
  rw [←add_zero (1:ℝ)]
  apply (t.const_add 1).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),hlog.eventually (eventually_gt_atTop 0)] with X hX hXq
  change 0 < log (X/q) at hXq
  simp only [Function.comp_apply,id_eq]
  rw [show 1+b/X=(X+b)/X by field_simp, log_div (by positivity) hX.ne']
  have e := log_div hX.ne' hq.ne'
  field_simp
  linarith

theorem density_cont (e m a : ℝ) {b : ℝ} (hb : 0<b) :
    ContinuousOn (fun s => s*density e m a s) (Ici b) := by
  have hc : Continuous chord :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=kernel) (by unfold Function.uncurry kernel; fun_prop) 0 1
  intro s hs
  have h := (hb.trans_le hs).ne'
  unfold density electric magnetic
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch:=assumption)


theorem control {f : ℝ → ℝ} {L b δ : ℝ} (hb : 0<b)
    (hc : ContinuousOn f (Ici b)) (hl : Tendsto f atTop (𝓝 L)) (hd : 0<δ) :
    ∃ K : ℝ, ∀ X : ℝ, 0 < X →
      IntegrableOn (fun s => f s * weight X s) (Ioi b) ∧
      |(∫ s in Ioi b, f s * weight X s) - L * (log (X+b)-log b)| ≤
        K + δ * (log (X+b)-log b) := by
  obtain ⟨c,hc'⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hl δ hd)
  let g := (Ioc b c).indicator (fun s => |f s-L| * s⁻¹)
  have hg : IntegrableOn g (Ioi b) := by
    have hi : IntegrableOn (fun s => |f s-L| * s⁻¹) (Icc b c) :=
      (((hc.sub continuousOn_const).abs.mul
        (continuousOn_id.inv₀ (fun s hs => (hb.trans_le hs).ne'))).mono
          (show Icc b c ⊆ Ici b from fun _ h => h.1)).integrableOn_compact isCompact_Icc
    exact ((integrable_indicator_iff measurableSet_Ioc).2 (hi.mono_set Ioc_subset_Icc_self)).integrableOn
  refine ⟨∫ s in Ioi b, g s,fun X hX => ?_⟩
  obtain ⟨hi,he⟩ := mass hX hb
  have bound : ∀ᵐ s ∂volume.restrict (Ioi b),
      ‖(f s-L)*weight X s‖ ≤ g s + δ*weight X s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hp := hb.trans hs
    have hn := weight_nonneg hX hp
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hn]
    by_cases h : s ≤ c
    · rw [show g s = _ from indicator_of_mem (show s ∈ Ioc b c from ⟨hs,h⟩) _]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
        (sub_le_self _ (by positivity : 0 ≤ (X+s)⁻¹)) (abs_nonneg _)) (by positivity)
    · rw [show g s = 0 from indicator_of_notMem (fun x => h x.2) _,zero_add]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using (hc' s (le_of_not_ge h)).le) hn
  have ht := hg.add (hi.const_mul δ)
  have herr : IntegrableOn (fun s => (f s-L)*weight X s) (Ioi b) := by
    refine Integrable.mono' ht ?_ bound
    exact ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
      |>.sub aestronglyMeasurable_const).mul hi.aestronglyMeasurable
  have hf : IntegrableOn (fun s => f s * weight X s) (Ioi b) := by
    simpa [IntegrableOn,Pi.add_def,sub_mul] using herr.add (hi.const_mul L)
  refine ⟨hf,?_⟩
  rw [←he,←integral_const_mul,←integral_sub hf (hi.const_mul L),←integral_const_mul,
    ←integral_add hg (hi.const_mul δ)]
  simp_rw [←sub_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae herr.norm ht bound)



theorem abelian {f : ℝ → ℝ} {L b q : ℝ} (hb : 0<b) (hq : 0<q)
    (hc : ContinuousOn f (Ici b)) (hl : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun X => (∫ s in Ioi b, f s * weight X s) / log (X/q)) atTop (𝓝 L) := by
  let M := fun X => log (X+b)-log b
  have hlog : Tendsto (fun X => log (X/q)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.atTop_div_const hq)
  have hM : Tendsto (fun X => M X/log (X/q)) atTop (𝓝 1) := mass_limit hb hq
  have err : Tendsto (fun X => ((∫ s in Ioi b, f s * weight X s)-L*M X)/log (X/q))
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨K,hK⟩ := control hb hc hl (half_pos hε)
    have t := ((tendsto_const_nhds (x:=K)).div_atTop hlog).add (hM.const_mul (ε/2))
    rw [zero_add,mul_one] at t
    filter_upwards [eventually_gt_atTop (0:ℝ),hlog.eventually (eventually_gt_atTop 0),
      t.eventually (gt_mem_nhds (half_lt_self hε))] with X hX hD h
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hD]
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right (hK X hX).2 hD.le)
    rw [add_div,mul_div_assoc]
    exact h
  have t := err.add (hM.const_mul L)
  rw [zero_add,mul_one] at t
  apply t.congr
  intro X
  ring

theorem stieltjes {e m a : ℝ} (hm : 0<m) (ha : 0<a) :
    Tendsto (fun X => X/log (X/m^2) *
      ∫ s in Ioi (4*m^2), density e m a s/(s+X)) atTop (𝓝 (leading e m a)) := by
  have hb : 0<4*m^2 := by positivity
  apply (abelian hb (sq_pos_of_pos hm) (density_cont e m a hb) (density_limit e m ha)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  rw [←integral_const_mul,div_eq_mul_inv,←integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hp := hb.trans hs
  unfold weight
  field_simp
  ring

theorem unsubtracted {e m a : ℝ} (hm : 0<m) (ha : 0<a) :
    IntegrableOn (fun s => density e m a s / s) (Ioi (4*m^2)) := by
  have hb : 0<4*m^2 := by positivity
  obtain ⟨_,h⟩ := control hb (density_cont e m a hb) (density_limit e m ha) zero_lt_one
  have hi := (h 1 zero_lt_one).1
  apply Integrable.mono' (hi.norm.const_mul (1+1/(4*m^2)))
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro s hs
    have hc := (density_cont e m a hb).continuousAt (Ici_mem_nhds (show 4*m^2 < s from hs))
    have hp := (hb.trans hs).ne'
    have hh := hc.div (continuousAt_id (x:=s)) hp
    apply ContinuousAt.continuousWithinAt
    apply (hh.div continuousAt_id hp).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (hb.trans hs)] with y hy
    simp [hy.ne']
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hp := hb.trans hs
  change ‖_‖ ≤ _ * ‖s * density e m a s * weight 1 s‖
  rw [show s * density e m a s * weight 1 s = density e m a s / (1+s) by
    unfold weight; field_simp;ring, norm_div,norm_div,Real.norm_of_nonneg hp.le,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1+s)]
  have h' : 4*m^2 < s := hs
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h'.le (norm_nonneg (density e m a s))]


end UV.RelativePair
