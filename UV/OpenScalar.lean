import UV.OpenDirac

/-! The same measure suppresses every polynomial vector weight and leaves a nonzero scalar limit. The estimates apply before any alternative source identification. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkGround
namespace UV.OpenRadial
variable {α p A m r z : ℝ}



variable {w : ℝ → ℝ}

theorem Tip.scalar_limit (hw : Tip p A w) (α : ℝ) (hm : 0<m) :
    Tendsto (scalar α m w) atTop (𝓝 (1/m)) := by
  have hi : IntegrableOn (fun r => w r*(m/m^2)) unitBand := hw.integrable.mul_const _
  have hlim : (∫ r in unitBand, w r*(m/m^2)) = 1/m := by
    rw [integral_mul_const,hw.prob]
    field_simp
  rw [←hlim]
  apply tendsto_integral_filter_of_dominated_convergence (fun r => w r*(m/m^2))
      (F := fun z r => w r*mass α m z r) _ _ hi
  · filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hr
    have h : Tendsto (fun z : ℝ => z * heat α z r ^2) atTop (𝓝 0) := by
      have H := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (2*r^α)
        (mul_pos two_pos (rpow_pos_of_pos hr.1 _))
      apply H.congr
      intro z
      rw [rpow_one,heat,sq,←exp_add]
      congr 2
      ring
    have hg := (h.const_add (m^2))
    rw [add_zero] at hg
    exact ((tendsto_const_nhds (x:=m)).div hg (by positivity)).const_mul _
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz using
      (hw.scalar_integral α hm hz).aestronglyMeasurable
  filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz
  filter_upwards with r
  have hr : 0 ≤ mass α m z r := div_nonneg hm.le ((sq_nonneg _).trans (denom_lower α m r hz))
  rw [Real.norm_of_nonneg (mul_nonneg (hw.nonneg r) hr)]
  exact mul_le_mul_of_nonneg_left (div_le_div₀ hm.le le_rfl (by positivity) (denom_lower α m r hz))
    (hw.nonneg r)

theorem Tip.rapid (hw : Tip p A w) (hm : 0<m) (ha : 0<α) (hp : 0<p) (hA : 0<A) (N : ℝ) :
    Tendsto (fun z : ℝ => z^N*vector α m w z) atTop (𝓝 0) := by
  have hc : 0<cost α p A := by unfold cost factor; positivity
  have hs := (logarithmic ha hp 0 N 0).add (hw.rate hm ha hp hA)
  simp only [neg_zero,zero_add,mul_zero,sub_zero] at hs
  have hn := hs.eventually_lt_const (show -cost α p A < -cost α p A / 2 by linarith)
  have l := Real.tendsto_exp_atBot.comp
    ((scale_increases ha hp).const_mul_atTop_of_neg (show -cost α p A/2 < 0 by linarith))
  apply squeeze_zero' _ _ l
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz using
      (mul_pos (rpow_pos_of_pos hz _) (hw.vector_pos α hm hz.le)).le
  filter_upwards [hn,eventually_gt_atTop (0:ℝ)] with z hz hz'
  simp only [Function.comp_apply]
  rw [←log_le_log_iff (mul_pos (rpow_pos_of_pos hz' _) (hw.vector_pos α hm hz'.le)) (exp_pos _),
    log_mul (by positivity) (hw.vector_pos α hm hz'.le).ne',log_rpow hz',log_exp]
  rw [←add_div] at hz
  exact ((div_lt_iff₀ (scale_pos α p hz')).mp hz).le

end UV.OpenRadial
