import UV.ContinueNormalLatticeCells
import UV.DepthAsymptotics

/-! The rescaled one-mode logarithm of the straight heat-link determinant.
The mode at the origin has to be excluded from pointwise convergence. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace UV.HeatLinkDeterminant

def profile (L s : ℝ) := log (1+L*s*exp (L*(1-s)))/L

theorem profile_nonneg {L s : ℝ} (hL : 0<L) (hs : 0≤s) : 0 ≤ profile L s :=
  div_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity))) hL.le

theorem profile_upper {L s : ℝ} (hL : 0<L) (hs : 0≤s) :
    profile L s ≤ max (1-s) 0 + log (1+L*s)/L := by
  let y := max (1-s) 0
  have h₁ : 1 ≤ exp (L*y) := one_le_exp (mul_nonneg hL.le (le_max_right ..))
  have h₂ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left (1-s) 0) hL.le)
  have h : 1+L*s*exp (L*(1-s)) ≤ exp (L*y)*(1+L*s) := by
    nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ (mul_nonneg hL.le hs)]
  have he := log_le_log (by positivity) h
  rw [log_mul (exp_pos _).ne' (by positivity),log_exp] at he
  apply (div_le_iff₀ hL).mpr
  change _ ≤ (y+_/L)*L
  rwa [add_mul,div_mul_cancel₀ _ hL.ne',mul_comm y]

theorem profile_lower {L s : ℝ} (hL : 0<L) (hs : 0≤s) (hLs : 1≤L*s) :
    max (1-s) 0 ≤ profile L s := by
  apply max_le _ (profile_nonneg hL hs)
  apply (le_div_iff₀ hL).mpr
  calc
    _ = log (exp (L*(1-s))) := by rw [log_exp,mul_comm]
    _ ≤ _ := log_le_log (exp_pos _) (by nlinarith only [mul_le_mul_of_nonneg_right hLs (exp_pos (L*(1-s))).le])

theorem profile_gaussian_tail {L s : ℝ} (hL : 1≤L) (hs : 1≤s) :
    profile L s ≤ s*exp (1-s) := by
  have hpos : 0<L := zero_lt_one.trans_le hL
  have hs₀ := zero_le_one.trans hs
  apply (div_le_iff₀ hpos).mpr
  have hlog := log_le_sub_one_of_pos (show 0<1+L*s*exp (L*(1-s)) by positivity)
  have hexp := exp_le_exp.mpr (show L*(1-s) ≤ 1-s by nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hs)])
  nlinarith only [hlog,mul_le_mul_of_nonneg_left hexp (mul_nonneg hpos.le hs₀)]

/-- Joint limit in the logarithmic scaling parameter and squared momentum.
This also allows rounded lattice sampling at points approaching a nonzero
continuum momentum. -/
theorem profile_limit {ι : Type*} {l : Filter ι} {L s : ι → ℝ} {a : ℝ}
    (hL : Tendsto L l atTop) (hs : Tendsto s l (𝓝 a)) (ha : 0<a) :
    Tendsto (fun i => profile (L i) (s i)) l (𝓝 (max (1-a) 0)) := by
  let M := a+1
  have hM : 0<M := by dsimp [M]; linarith
  have hlog : Tendsto (fun z : ℝ => log z/z) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hsmall : Tendsto (fun i => log (L i)/L i + log (1+M)/L i) l (𝓝 0) := by
    simpa using (hlog.comp hL).add ((tendsto_const_nhds (x := log (1+M))).div_atTop hL)
  have hp : Tendsto (fun i => max (1-s i) 0) l (𝓝 (max (1-a) 0)) :=
    (tendsto_const_nhds.sub hs).max tendsto_const_nhds
  have hcond : ∀ᶠ i in l, 1≤L i ∧ a/2<s i ∧ s i<M ∧ 1≤L i*s i := by
    filter_upwards [hL.eventually_ge_atTop 1,hs.eventually_const_lt (show a/2<a by linarith),
      hs.eventually_lt_const (show a<M by dsimp [M]; linarith),hL.eventually_ge_atTop (2/a)] with i hi hi₂ hi₃ hi₄
    refine ⟨hi,hi₂,hi₃,?_⟩
    have h := mul_le_mul hi₄ hi₂.le (by positivity : 0≤a/2) (zero_le_one.trans hi)
    field_simp [ha.ne'] at h
    nlinarith only [h,ha]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hp (by simpa using hp.add hsmall)
  · filter_upwards [hcond] with i hi
    exact profile_lower (zero_lt_one.trans_le hi.1) (by linarith [hi.2.1]) hi.2.2.2
  · filter_upwards [hcond] with i hi
    have hpos := zero_lt_one.trans_le hi.1
    have hn : 0≤s i := by linarith [hi.2.1]
    have hlog' := log_le_log (by positivity : 0<1+L i*s i)
      (show 1+L i*s i ≤ L i*(1+M) by nlinarith only [hi.1,mul_le_mul_of_nonneg_left hi.2.2.1.le hpos.le])
    rw [log_mul hpos.ne' (by positivity)] at hlog'
    apply (profile_upper hpos hn).trans
    apply add_le_add_left
    simpa only [←add_div] using div_le_div_of_nonneg_right hlog' hpos.le

end UV.HeatLinkDeterminant
