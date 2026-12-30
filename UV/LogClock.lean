import UV.LogPrimitive

/-! Both conformal-time inequalities use an actual interior reference radius. A germ equality at the tip suffices. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.LogProfile
local notation "V" => OSFourSpace
variable {a m δ σ R L κ r : ℝ}



variable {β c q : ℝ} {f : ℝ → ℝ}

def cusp (c β r : ℝ) := c*r^3*ell r^(-β)
def time (f : ℝ → ℝ) (a r : ℝ) := ∫ x in r..a, (f x)⁻¹

theorem reference (hc : 0<c) (he : f =ᶠ[𝓝[>] (0:ℝ)] cusp c β) :
    ∃ a ∈ Ioo (0:ℝ) 1, ∀ r ∈ Ioc 0 a, time f a r = duration β r a / c := by
  obtain ⟨a,ha,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (he.and (Ioo_mem_nhdsGT zero_lt_one))
  have ha' := (h (show a ∈ Ioc 0 a from ⟨ha,le_rfl⟩)).2
  refine ⟨a,ha',fun r hr => ?_⟩
  rw [time,duration,←intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hr.2]
  intro x hx
  have H := h (show x∈Ioc 0 a from ⟨hr.1.trans_le hx.1,hx.2⟩)
  have he' := ell_pos H.2
  have hx0 := H.2.1
  have eh : f x=cusp c β x := H.1
  dsimp only
  rw [eh,cusp,rpow_neg he'.le,step]
  field_simp

theorem ant_top (hb : 0<β) : Tendsto (ant β) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ ((tendsto_rpow_atTop hb).comp ell_top)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  exact le_div_self (rpow_nonneg (ell_pos hr).le _) (sq_pos_of_pos hr.1)
    (pow_le_one₀ hr.1.le hr.2.le)

theorem duration_ratio (hb : 1<β) (ha : a ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun r => 2*duration β r a / ant β r) (𝓝[>] 0) (𝓝 1) := by
  have hl := ((tendsto_const_nhds (x:=ant β a)).div_atTop (ant_top (zero_lt_one.trans hb))).add
    ((tendsto_const_nhds (x:=β/2)).div_atTop ell_top)
  have hu := hl.const_sub 1
  rw [add_zero,sub_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hu tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT ha.1] with r hr
    have hr' : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1,hr.2.trans ha.2⟩
    have ht := ant_pos β hr'
    have he := ell_pos hr'
    have hh := (duration_bounds hb hr.1 hr.2.le ha.2).1
    have heq : ant (β-1) r = ant β r / ell r := by
      rw [ant,ant,rpow_sub_one he.ne',div_right_comm]
    rw [heq] at hh
    rw [le_div_iff₀ ht,sub_mul,add_mul,div_mul_cancel₀ _ ht.ne',div_mul_eq_mul_div]
    rw [←mul_div_assoc] at hh
    linarith only [hh]
  filter_upwards [Ioo_mem_nhdsGT ha.1] with r hr
  rw [div_le_iff₀ (ant_pos β ⟨hr.1,hr.2.trans ha.2⟩),one_mul]
  exact (duration_bounds hb hr.1 hr.2.le ha.2).2

theorem cost_ratio (hb : 1<β) (ha : a ∈ Ioo (0:ℝ) 1)
    (ht : ∀ r ∈ Ioc (0:ℝ) a,time f a r=duration β r a/c) (q : ℝ) :
    Tendsto (fun r => 2*q*time f a r/ant β r) (𝓝[>] 0) (𝓝 (q/c)) := by
  have h := (duration_ratio hb ha).const_mul (q/c)
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [Ioc_mem_nhdsGT ha.1] with r hr
  rw [ht _ hr]
  ring

end UV.LogProfile
