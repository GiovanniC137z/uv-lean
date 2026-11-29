import UV.HeatLinkCollarDeterminant

/-! Competition between the charged ground barrier and the actual
zero-field determinant for a general positive depth exponent. -/

noncomputable section
open Real Set Filter UV.CollarEigenmode
open scoped Topology
namespace UV.HeatLinkDeterminant

def powerLog (b : NormalReciprocalBasis) (m α r : ℝ) := radialVacuumLog b m 1 (r^α)

theorem power_log_asymptotic (b : NormalReciprocalBasis) {m α : ℝ} (hm : 0<m) (hα : 0<α) :
    Tendsto (fun r : ℝ => powerLog b m α r*r^(2*α)/(1-log r)^3) (𝓝[>] 0)
      (𝓝 (π^2/(12*cellVolume b)*α^3)) := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hθ : Tendsto (fun r : ℝ => r^α) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa [zero_rpow hα.ne'] using (continuous_rpow_const hα.le).continuousAt.tendsto.comp hid,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r (hr : r∈Ioi 0)
    exact rpow_pos_of_pos hr _
  have hden : Tendsto (fun r : ℝ => 1-log r) (𝓝[>] 0) atTop := by
    apply tendsto_atTop.mpr
    intro a
    exact (tendsto_log_nhdsGT_zero.eventually_le_atBot (1-a)).mono fun _ hi => by linarith
  have hrat : Tendsto (fun r : ℝ => α+(1-α)/(1-log r)) (𝓝[>] 0) (𝓝 α) := by
    simpa using (tendsto_const_nhds (x := α)).add ((tendsto_const_nhds (x := 1-α)).div_atTop hden)
  have H := ((radialVacuumLog_asymptotic b hm zero_lt_one).comp hθ).mul (hrat.pow 3)
  simp only [one_pow,div_one] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have hd : 0<1-log r := by linarith [log_nonpos hr.1.le hr.2.le]
  have hD : 0<1-α*log r := by linarith [mul_nonpos_of_nonneg_of_nonpos hα.le (log_nonpos hr.1.le hr.2.le)]
  have hrp := rpow_pos_of_pos hr.1 α
  have he : r^(2*α) = (r^α)^2 := by rw [mul_comm (2:ℝ)]; exact Real.rpow_mul_natCast hr.1.le α 2
  change radialVacuumLog b m 1 (r^α)/logWeight 1 (r^α) * _ = _
  rw [powerLog,logWeight,he,log_rpow hr.1]
  field_simp [hrp.ne',hd.ne',hD.ne']
  ring

private theorem log_scale_decay {s : ℝ} (hs : 0<s) :
    Tendsto (fun r : ℝ => (1-log r)^3*r^s) (𝓝[>] 0) (𝓝 0) := by
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (3:ℝ) (neg_lt_zero.mpr hs)).tendsto_div_nhds_zero
  have h₀ : Tendsto (fun r : ℝ => |log r|^3*r^s) (𝓝[>] 0) (𝓝 0) := by
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with r (hr : r∈Ioi 0)
    change 0<r at hr
    simp only [rpow_neg hr.le,div_inv_eq_mul,rpow_ofNat]
  have he := h₀.const_mul 8
  simp only [mul_zero] at he
  apply squeeze_zero' _ _ he
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    exact mul_nonneg (pow_nonneg (by linarith [log_nonpos hr.1.le hr.2.le]) _) (rpow_nonneg hr.1.le _)
  · filter_upwards [self_mem_nhdsWithin,tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with r (hr : r∈Ioi 0) hlog
    rw [abs_of_nonpos (by linarith : log r≤0)]
    have hpow := pow_le_pow_left₀ (show 0≤1-log r by linarith) (show 1-log r ≤ 2*(-log r) by linarith) 3
    nlinarith only [mul_le_mul_of_nonneg_right hpow (rpow_nonneg hr.le s)]

theorem power_log_subcritical (b : NormalReciprocalBasis) {m α p : ℝ} (hm : 0<m) (hα : 0<α) (hp : 2*α<p) :
    Tendsto (fun r : ℝ => r^p*powerLog b m α r) (𝓝[>] 0) (𝓝 0) := by
  have h := (power_log_asymptotic b hm hα).mul (log_scale_decay (sub_pos.mpr hp))
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have hd : 1-log r≠0 := by linarith [log_nonpos hr.1.le hr.2.le]
  rw [rpow_sub hr.1 p (2*α)]
  field_simp [hd,(rpow_pos_of_pos hr.1 (2*α)).ne']

theorem power_log_critical_or_above (b : NormalReciprocalBasis) {m α p : ℝ} (hm : 0<m) (hα : 0<α) (hp : p≤2*α) :
    Tendsto (fun r : ℝ => r^p*powerLog b m α r) (𝓝[>] 0) atTop := by
  let K := π^2/(12*cellVolume b)*α^3
  have hk : 0<K := by dsimp [K]; have := cellVolume_pos b; positivity
  have hlim := (power_log_asymptotic b hm hα).eventually_const_lt (show K/2<K by linarith)
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [hlim,Ioo_mem_nhdsGT zero_lt_one,
    tendsto_log_nhdsGT_zero.eventually_le_atBot (-max 1 (M/(K/2)))] with r h hr hlog
  have hD : 1≤1-log r := by linarith [log_nonpos hr.1.le hr.2.le]
  have he := (lt_div_iff₀ (pow_pos (zero_lt_one.trans_le hD) 3)).mp h
  have hz : 0<powerLog b m α r := by
    rw [powerLog,radialVacuumLog_eq b hm zero_lt_one (rpow_pos_of_pos hr.1 _)]
    exact freeLog_pos b hm (sqrt_pos.mpr (mul_pos zero_lt_one (rpow_pos_of_pos hr.1 _)))
  have hpow := Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2.le hp
  have hM : M ≤ K/2*(1-log r)^3 := by
    have hD' := le_self_pow₀ hD (show 3≠0 by decide)
    have hM' : M/(K/2) ≤ (1-log r)^3 := by linarith [le_max_right 1 (M/(K/2))]
    rw [div_le_iff₀ (by positivity)] at hM'
    linarith only [hM']
  exact hM.trans (he.le.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hpow hz.le))

end UV.HeatLinkDeterminant
