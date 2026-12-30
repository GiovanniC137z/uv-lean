import UV.LogClock

/-! Resolve all comparisons including the case of equal leading coefficients. Keep an exponential margin of order at least 1/r² on both sides. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.LogProfile
local notation "V" => OSFourSpace
variable {a m δ σ R L κ r : ℝ}



variable {β c q : ℝ} {f : ℝ → ℝ} {b : NormalReciprocalBasis}

def accepted (D β K : ℝ) : Prop := 3<β ∨ β=3 ∧ D<K

theorem vacuum_ratio (b : NormalReciprocalBasis) (hm : 0<m) (hk : 0<κ) :
    Tendsto (fun r => radialVacuumLog b m κ r /ant 3 r) (𝓝[>] 0) (𝓝 (leading b κ)) := by
  have h := (radialVacuumLog_asymptotic b hm hk).mul
    ((((tendsto_const_nhds (x:=(1:ℝ))).div_atTop ell_top).add_const 1).pow 3)
  simp only [zero_add,one_pow,mul_one] at h
  rw [show leading b κ=π^2/(12*cellVolume b)/κ^2 by unfold leading;ring]
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have hpos := ell_pos hr
  have hp := hr.1
  change _ = radialVacuumLog b m κ r/(ell r^(3:ℝ)/r^2)
  have hp' : 0 < 1-log r := by rw [sub_eq_add_neg];exact add_pos zero_lt_one hpos
  rw [UV.CollarEigenmode.logWeight,show (3:ℝ)=↑(3:ℕ) by norm_num,rpow_natCast]
  field_simp
  unfold ell
  ring

theorem slower {F : ℝ → ℝ} {x y C : ℝ} (h : Tendsto (fun r => F r /ant x r) (𝓝[>] 0) (𝓝 C))
    (hlt : x<y) : Tendsto (fun r => F r /ant y r) (𝓝[>] 0) (𝓝 0) := by
  have hv := h.mul ((tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp ell_top)
  rw [mul_zero] at hv
  apply hv.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have he := ell_pos hr
  have hp := hr.1
  simp only [Function.comp_apply,ant,neg_sub,rpow_sub he]
  field_simp

theorem comparison {F G : ℝ → ℝ} {x y z : ℝ} (hy : y<z) (hx : 0≤x)
    (hf : Tendsto (fun r => F r /ant x r) (𝓝[>] 0) (𝓝 y))
    (hg : Tendsto (fun r => G r /ant x r) (𝓝[>] 0) (𝓝 z)) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), δ/r^2 ≤ G r - F r := by
  obtain ⟨δ,hd,he⟩ := exists_between (sub_pos.mpr hy)
  refine ⟨δ,hd,?_⟩
  filter_upwards [(hg.sub hf).eventually_const_lt he,ell_top.eventually_ge_atTop 1,
    Ioo_mem_nhdsGT zero_lt_one] with r hr hell hr'
  rw [←sub_div,lt_div_iff₀ (ant_pos x hr')] at hr
  refine le_trans ?_ hr.le
  rw [ant,←mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_right hd.le (one_le_rpow hell hx)) (sq_nonneg _)

theorem strict_accept (hm : 0<m) (hk : 0<κ) (hc : 0<c) (hq : 0<q) (hb : 1<β)
    (ha : a∈Ioo (0:ℝ) 1) (ht : ∀ r ∈ Ioc (0:ℝ) a,time f a r=duration β r a/c)
    (h : accepted (leading b κ) β (q/c)) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      δ/r^2 ≤ 2*q*time f a r - radialVacuumLog b m κ r := by
  have hp := cost_ratio hb ha ht q
  have hv := vacuum_ratio b hm hk
  rcases h with h|⟨rfl,h⟩
  · exact comparison (div_pos hq hc) (by linarith : 0≤β) (slower hv h) hp
  exact comparison h (by norm_num) hv hp

theorem strict_reject (hm : 0<m) (hk : 0<κ) (hc : 0<c) (hq : 0<q) (hb : 1<β)
    (ha : a∈Ioo (0:ℝ) 1) (ht : ∀ r ∈ Ioc (0:ℝ) a,time f a r=duration β r a/c)
    (h : ¬accepted (leading b κ) β (q/c)) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      δ/r^2 ≤ radialVacuumLog b m κ r - 2*q*time f a r := by
  have hp := cost_ratio hb ha ht q
  have hv := vacuum_ratio b hm hk
  have hl := leading_pos b hk
  unfold accepted at h
  push Not at h
  rcases h.1.lt_or_eq with hlt|rfl
  · exact comparison hl (by norm_num) (slower hp hlt) hv
  rcases (h.2 rfl).lt_or_eq with he|he
  · exact comparison he (by norm_num) hp hv
  refine ⟨leading b κ,hl,?_⟩
  filter_upwards [surplus b hm hk (show leading b κ < 3*leading b κ by linarith),
    ell_top.eventually_ge_atTop 1,(tendsto_log_atTop.comp ell_top).eventually_ge_atTop 1,
    Ioc_mem_nhdsGT ha.1] with r hv' h1 h2 hr
  have hr0 := hr.1
  have hu : 2*q*time f a r ≤ leading b κ * ((ell r)^3/r^2) := by
    rw [ht r hr,←he,show 2*q*(duration 3 r a/c)=q/c*(2*duration 3 r a) by ring]
    apply mul_le_mul_of_nonneg_left _ (div_pos hq hc).le
    simpa [ant] using (duration_bounds (show (1:ℝ)<3 by norm_num) hr0 hr.2 ha.2).2
  have he' : 1 ≤ (ell r)^2*log (ell r) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) h2
  rw [←div_le_iff₀' (by positivity)] at hv'
  rw [le_sub_iff_add_le]
  refine le_trans (add_le_add le_rfl hu) (le_trans ?_ hv')
  rw [←mul_div_assoc,←add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left he' hl.le]

end UV.LogProfile
