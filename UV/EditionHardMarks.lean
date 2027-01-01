import UV.EditionHardSlope

/-! The heat product and its capped version in the prescribed units m=L=1.
The multiplier h₀ is retained. The estimate is uniform even as transfer
vanishes. The derivative quotient then has a zero continuous extension. -/
noncomputable section
namespace UV.EditionHard
open UV.EditionParse Real Filter
open scoped Topology

def light (s : ℝ) := χ 246 (√(s*(1+s/4)))
def heatMark (b s x : ℝ) := light s * χ 246 (b*√(loss (1+x+s/4)))
def cap (s : ℝ) := 1-exp (-s)

theorem light_bound (s : ℝ) : |light s| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (normal_shell_characteristic_le_one _)

theorem cap_bound {s : ℝ} (hs : 0≤s) : 0 ≤ cap s ∧ cap s ≤ s := by
  unfold cap
  constructor
  · exact sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  · linarith [add_one_le_exp (-s)]

theorem mark_derivative {s x : ℝ} (hs : 0≤s) (hx : 1≤x) (b : ℝ) :
    let z := 1+x+s/4
    HasDerivAt (heatMark b s)
      (light s*(v (b*√(loss z))*(b*(((1-exp (-(z^2)))/z)/(2*√(loss z)))))) x := by
  intro z
  have hz : 1≤z := by unfold z; linarith
  have hpos : 0<z := by linarith
  have hL : 0<loss z := by linarith [loss_lower hpos,log_nonneg hz]
  have ht : HasDerivAt (fun y => 1+y+s/4) 1 x :=
    ((hasDerivAt_id' x).const_add 1).add_const _
  have hu : HasDerivAt (fun y => loss (1+y+s/4)) ((1-exp (-(z^2)))/z) x := by
    simpa only [Function.comp_def,mul_one] using (loss_derivative hpos).comp
      (h:=fun y => 1+y+s/4) x ht
  exact (((axis_ode _).1.comp (h:=fun y => b*√(loss (1+y+s/4))) x
    ((hu.sqrt hL.ne').const_mul b)).const_mul (light s))

theorem joint :
    ∃ C : ℝ, 0<C ∧ ∀ s b x : ℝ, 0≤s → 0≤b → b≤s → 1≤x →
    x * |deriv (heatMark b s) x| / s ≤ C*b/(1+b*√(log x))^3 := by
  obtain ⟨C,hC,hr⟩ := radial_slope
  refine ⟨C,hC,fun s b x hs hb hbs hx => ?_⟩
  rcases eq_or_lt_of_le hs with h|h
  · subst s; rw [div_zero]; positivity
  let z := 1+x+s/4
  have hx0 : 0<x := by linarith
  have hxz : x≤z := by dsimp [z]; linarith
  have hz := hx0.trans_le hxz
  have hlog : log x + 1/4 ≤ loss z :=
    (add_le_add_right (log_le_log hx0 hxz) _).trans (loss_lower hz)
  have hl : 0<loss z := by linarith [log_nonneg hx]
  let r := √(loss z)
  have hp : 0<r := sqrt_pos.mpr hl
  have hd : (1+b*√(log x))^3 ≤ (1+b*r)^3 :=
    pow_le_pow_left₀ (by positivity)
      (add_le_add_left (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith : log x ≤ loss z)) hb) _) _
  let a := (1-exp (-(z^2)))/z
  have ha : 0≤a := div_nonneg
    (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))) hz.le
  have hw : x*a ≤ 1 := by
    rw [show x*a = x*(1-exp (-(z^2)))/z by dsimp [a]; ring,div_le_iff₀ hz]
    nlinarith [mul_pos hx0 (exp_pos (-(z^2)))]
  rw [(mark_derivative hs hx b).deriv]
  change x * |light s * (v (b*r)*(b*(a/(2*r))))| / s ≤ _
  have hv := hr (b*r) (by positivity)
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤b*(a/(2*r)))]
  calc
    _ ≤ x * (1 * (C*(b*r)/(1+b*r)^3 * (b*(a/(2*r))))) / s := by
      gcongr
      exact light_bound s
    _ = (C*b/(1+b*r)^3) * ((x*a)*b/(2*s)) := by field_simp
    _ ≤ (C*b/(1+b*r)^3) := by
      apply mul_le_of_le_one_right (by positivity)
      rw [div_le_one (by positivity : 0<2*s)]
      nlinarith
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hd

theorem uncapped :
    ∃ C : ℝ, 0<C ∧ ∀ s x : ℝ, 0≤s → 1≤x →
      x * |deriv (heatMark s s) x| / s ≤ C*s/(1+s*√(log x))^3 := by
  obtain ⟨C,hC,h⟩ := joint
  exact ⟨C,hC, fun s x hs hx => h s s x hs hs le_rfl hx⟩

theorem capped :
    ∃ C : ℝ, 0<C ∧ ∀ s x : ℝ, 0≤s → 1≤x →
      |x*(deriv (heatMark (cap s) s) x/s)| ≤ C*cap s/(1+cap s*√(log x))^3 := by
  obtain ⟨C,hC,h⟩ := joint
  refine ⟨C,hC,fun s x hs hx => ?_⟩
  rw [abs_mul,abs_div,abs_of_nonneg hs,abs_of_pos (by linarith : 0<x),←mul_div_assoc]
  exact h s (cap s) x hs (cap_bound hs).1 (cap_bound hs).2 hx

theorem removable (b : ℝ → ℝ) (hb : ∀ s, 0≤s → 0≤b s ∧ b s ≤ s)
    {x : ℝ} (hx : 1≤x) :
    Tendsto (fun s => deriv (heatMark (b s) s) x/s) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := joint
  have ht : Tendsto (fun s => C*s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)) (a:=0))).const_mul C
  apply squeeze_zero_norm' _ ht
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0≤s := le_of_lt hs
  obtain ⟨h₀,h₁⟩ := hb s hs'
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg hs']
  exact (div_le_div_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg _) hx) hs').trans
    ((h _ _ _ hs' h₀ h₁ hx).trans ((div_le_self (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))).trans (by gcongr)))

end UV.EditionHard
