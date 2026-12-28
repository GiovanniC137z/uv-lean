import UV.ZeroCollarHolonomy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The truncated proper-time integrals tend to positive infinity.
In particular, cancellation cannot make the improper integral finite. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy
open scoped Topology
namespace UV.QuarticTrace

variable (B : Channels) {s t a : ℝ}

theorem heat_time_le (S : Family) (hs : 0<s) (hst : s≤t) (x : ℝ) (hx : 0≤x) :
    heat S t x ≤ heat S s x := by
  rw [heat_eq S hx,heat_eq S hx]
  exact ((S x hx).summable hx (hs.trans_le hst)).tsum_le_tsum
    (fun i => exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hst)
      ((S x hx).positive i).le)) ((S x hx).summable hx hs)

theorem periodic_time_le (hs : 0<s) (hst : s≤t) (a : ℝ) :
    periodicTrace B t a ≤ periodicTrace B s a := by
  rw [periodic_eq B (hs.trans_le hst),periodic_eq B hs]
  exact (heat_summable radialFamily (hs.trans_le hst) a).tsum_le_tsum
    (fun _ => heat_time_le radialFamily hs hst _ (sq_nonneg _))
    (heat_summable radialFamily hs a)

theorem weighted_interval (hs : 0<s) (hst : s≤t) (a : ℝ) :
    IntervalIntegrable (fun x => periodicTrace B x a/x) volume s t := by
  apply AntitoneOn.intervalIntegrable
  rw [uIcc_of_le hst]
  intro x hx y _ hxy
  have hp := hs.trans_le hx.1
  have hn : 0≤periodicTrace B x a := by
    rw [periodic_eq B hp]
    exact tsum_nonneg fun _ => heat_nn _ _ _
  exact (div_le_div_of_nonneg_right (periodic_time_le B hp hxy a)
    (hp.trans_le hxy).le).trans (div_le_div_of_nonneg_left hn hp hxy)

theorem loss_interval (hs : 0<s) (hst : s≤t) (a : ℝ) :
    IntervalIntegrable (fun x => traceLoss B a x/x) volume s t := by
  simp only [traceLoss,sub_div]
  exact (weighted_interval B hs hst 0).sub (weighted_interval B hs hst a)

theorem loss_floor (ha : ∀ m : ℤ,a≠(m:ℝ)) :
    ∀ᶠ x in 𝓝[>] (0:ℝ),quarticHolonomyConstant a/2≤traceLoss B a x := by
  obtain ⟨hl,hc,_⟩ := quartic_holonomy B ha
  filter_upwards [hl.eventually (Ioi_mem_nhds (half_lt_self hc)),
    Ioo_mem_nhdsGT zero_lt_one] with x h hx
  have hp : 0<x := hx.1
  have hu : x^(3/8:ℝ)≤1 := by
    simpa using Real.rpow_le_rpow hp.le hx.2.le (by norm_num : (0:ℝ)≤3/8)
  change quarticHolonomyConstant a/2 < x^(3/8:ℝ)*traceLoss B a x at h
  have hv : 0<traceLoss B a x := pos_of_mul_pos_right ((half_pos hc).trans h)
    (Real.rpow_nonneg hp.le _)
  exact h.le.trans (mul_le_of_le_one_left hv.le hu)

theorem proper_time_infinite (ha : ∀ m : ℤ,a≠(m:ℝ)) {T : ℝ} (hT : 0<T) :
    Tendsto (fun ε => ∫ x in ε..T,traceLoss B a x/x) (𝓝[>] 0) atTop := by
  obtain ⟨η,hη,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (loss_floor B ha)
  let δ := min (η/2) T
  have hd : 0<δ := lt_min (half_pos hη) hT
  have hd' : δ<η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hdT : δ≤T := min_le_right _ _
  let c := quarticHolonomyConstant a/2
  have hc : 0<c := half_pos (quarticHolonomyConstant_positive ha)
  let k := ∫ x in δ..T,traceLoss B a x/x
  refine tendsto_atTop.2 fun R => ?_
  filter_upwards [Ioo_mem_nhdsGT hd,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (log δ-(R-k)/c)] with ε he hlog
  have hx : 0<ε := he.1
  have hy : ε≤δ := he.2.le
  have hn : (0:ℝ) ∉ uIcc ε δ := by rw [uIcc_of_le hy];exact fun hz => hx.not_ge hz.1
  have hi : IntervalIntegrable (fun x : ℝ => x⁻¹) volume ε δ :=
    (continuousOn_inv₀.mono (by simpa only [subset_compl_singleton_iff] using hn)).intervalIntegrable
  have hn' : (∫ x in ε..δ,c*x⁻¹) ≤ ∫ x in ε..δ,traceLoss B a x/x := by
    apply intervalIntegral.integral_mono_on hy (hi.const_mul _) (loss_interval B hx hy a)
    intro x hxi
    have hp := hx.trans_le hxi.1
    change c*x⁻¹≤traceLoss B a x/x
    rw [←div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (h ⟨hp,hxi.2.trans_lt hd'⟩) hp.le
  rw [intervalIntegral.integral_const_mul,integral_inv hn,log_div hd.ne' hx.ne'] at hn'
  rw [←intervalIntegral.integral_add_adjacent_intervals (loss_interval B hx hy a)
    (loss_interval B hd hdT a)]
  apply sub_le_iff_le_add.mp
  apply le_trans _ hn'
  rw [mul_comm]
  change R-k ≤ (log δ-log ε)*c
  exact (div_le_iff₀ hc).mp (by linarith)

end UV.QuarticTrace
