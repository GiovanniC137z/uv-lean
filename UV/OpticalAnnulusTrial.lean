import UV.NeutralTipGridClock
import UV.NeutralTipGroundCharge
import UV.ContinueSeamHardyLimit
import UV.OpticalVolumeConfinement
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
noncomputable section
namespace UV.OpticalPairVolume.Annuli
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.OpticalCurrentCone UV.NeutralTipCharge
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ComplexInnerProductSpace ComplexConjugate ContDiff Topology

/-! A trial state for the actual neutral Friedrichs operator. Its
half-density is a smooth compact bump scaled by δ². This gives a
δ⁵ squared overlap and a δ³ kinetic form, with no killed-process input. -/

open private wave wave_coe on_interval real_pair_read real_remainder heatRemainder
  from UV.NeutralTipHeatIncrement

private def bump : ContDiffBump (3/2:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
private def p : ℝ → ℝ := bump
private theorem smooth : ContDiff ℝ ∞ p := bump.contDiff
private theorem smooth' : ContDiff ℝ ∞ (deriv p) := (contDiff_infty_iff_deriv.mp smooth).2
private theorem off (x : ℝ) (hx : x ∉ Icc (1:ℝ) 2) : p x = 0 := by
  apply bump.zero_of_le_dist
  rw [Real.dist_eq]
  change (1:ℝ)/2 ≤ _
  simp only [mem_Icc,not_and_or,not_le] at hx
  rcases hx with h|h <;> cases le_total 0 (x-3/2) with
  | inl ha => rw [abs_of_nonneg ha]; linarith
  | inr ha => rw [abs_of_nonpos ha]; linarith

private def src (x : ℝ) := -deriv (deriv p) x + 2 / (max x 1)^2 * p x

private theorem csrc : Continuous src := by
  exact (smooth'.continuous_deriv (by simp)).neg.add
    ((continuous_const.div ((continuous_id.max continuous_const).pow 2)
      fun x => by change (max x 1)^2 ≠ (0:ℝ); positivity).mul smooth.continuous)

def trial (a δ r : ℝ) := a*δ^2*p (r/δ)
private theorem trial_cont (a δ : ℝ) : Continuous (trial a δ) :=
  continuous_const.mul (smooth.continuous.comp (continuous_id.div_const _))

private theorem domain {δ : ℝ} (hd : 0<δ) (hδ : 2*δ<1) (a : ℝ) :
    ∃ f v : RadialL2, complexNeutralGreen f = v ∧
      ((v : ℝ→ℂ) =ᵐ[radialMeasure] fun r => (trial a δ r : ℂ)) ∧
      ((f : ℝ→ℂ) =ᵐ[radialMeasure] fun r => (↑(a*src (r/δ)):ℂ)) := by
  let j := fun r => a * src (r/δ)
  have cj : Continuous j := continuous_const.mul (csrc.comp (continuous_id.div_const δ))
  have d₁ (r : ℝ) : HasDerivAt (trial a δ) (a*δ*deriv p (r/δ)) r := by
    have h := ((smooth.differentiable (by simp) (r/δ)).hasDerivAt.comp r
      ((hasDerivAt_id r).div_const δ)).const_mul (a*δ^2)
    apply h.congr_deriv
    field_simp
  have d₂ (r : ℝ) : HasDerivAt (fun x => a*δ*deriv p (x/δ)) (a*deriv (deriv p) (r/δ)) r := by
    have h := ((smooth'.differentiable (by simp) (r/δ)).hasDerivAt.comp r
      ((hasDerivAt_id r).div_const δ)).const_mul (a*δ)
    apply h.congr_deriv
    field_simp
  have wall : trial a δ 1 = 0 := by
    have hh : 2<1/δ := (lt_div_iff₀ hd).mpr hδ
    rw [trial,off _ (fun h => hh.not_ge h.2),mul_zero]
  refine ⟨wave j cj,wave _ (trial_cont a δ),?_,wave_coe ..,wave_coe ..⟩
  unfold wave
  rw [complex_neutral_green_lift]
  congr 1
  apply Lp.ext
  filter_upwards [radial_green_operator_apply (regularRadial j cj),regularRadial_coe _ (trial_cont a δ),
    on_interval] with r hr hw interior
  rw [hr,hw,integral_congr_ae ((regularRadial_coe j cj).mono fun s hs =>
    congrArg (neutralGreen r s * ·) hs),←intervalIntegral.integral_of_le zero_le_one]
  apply neutral_green_solves d₁ d₂ cj wall _ interior
  intro x hx
  dsimp only [j,trial,src]
  by_cases h : 1 ≤ x/δ
  · rw [max_eq_left h]
    have hh := hx.1
    field_simp
  · rw [off _ (fun hh => h hh.1)]
    ring

private def mass := ∫ x in (0:ℝ)..2, p x*p x
private def cost := ∫ x in (0:ℝ)..2, p x*src x

private theorem mass_pos : 0 < mass := by
  refine intervalIntegral.integral_pos (by norm_num) (smooth.continuous.mul smooth.continuous).continuousOn
    (fun x _ => mul_self_nonneg _) ⟨3/2,by constructor <;> norm_num,?_⟩
  have h : p (3/2) = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
  rw [h,one_mul]
  exact zero_lt_one

private theorem scaling {δ : ℝ} (hd : 0<δ) (hδ : 2*δ<1) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ r, p (r/δ)*g (r/δ) ∂radialMeasure) = δ * ∫ x in (0:ℝ)..2, p x*g x := by
  rw [←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_comp_div
    (fun x => p x*g x) hd.ne',zero_div,smul_eq_mul]
  have h : 2<1/δ := (lt_div_iff₀ hd).mpr hδ
  have c := smooth.continuous.mul hg
  rw [←intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 2)
    (c.intervalIntegrable 2 (1/δ))]
  have e : (∫ x in (2:ℝ)..1/δ,p x*g x) = 0 := by
    rw [intervalIntegral.integral_of_le h.le]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [off x (fun hx' => hx.1.not_ge hx'.2),zero_mul]
  rw [e,add_zero]

private theorem trial_data {δ : ℝ} (hd : 0<δ) (hδ : 2*δ<1) (a : ℝ) :
    ∃ f v : RadialL2, complexNeutralGreen f = v ∧
      ((v : ℝ→ℂ) =ᵐ[radialMeasure] fun r => (trial a δ r : ℂ)) ∧
      (⟪v,v⟫).re = a^2*mass*δ^5 ∧ (⟪v,f⟫).re = a^2*cost*δ^3 := by
  obtain ⟨f,v,hg,hv,hf⟩ := domain hd hδ a
  refine ⟨f,v,hg,hv,?_,?_⟩
  · rw [real_pair_read hv hv]
    simp_rw [trial,show ∀ z : ℝ, a*δ^2*z*(a*δ^2*z) = (a*δ^2)^2*(z*z) from fun z => by ring]
    rw [integral_const_mul,scaling hd hδ p smooth.continuous]
    unfold mass
    ring
  · rw [real_pair_read hv hf]
    simp_rw [trial,show ∀ z w : ℝ, a*δ^2*z*(a*w) = (a^2*δ^2)*(z*w) from fun z w => by ring]
    rw [integral_const_mul,scaling hd hδ src csrc]
    unfold cost
    ring


private theorem small_exp {x : ℝ} (h : 0≤x) (h' : x≤1/2) :
    exp (-2*x) ≤ 1-x := by
  rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  exact le_trans (show 1≤(1-x)*(2*x+1) by nlinarith)
    (mul_le_mul_of_nonneg_left (add_one_le_exp (2*x)) (by linarith))

private def rate := |cost|/mass+1

private theorem short_heat {δ a : ℝ} (hd : 0<δ) (ha : 0<a) (f v : RadialL2)
    (hg : complexNeutralGreen f = v)
    (hm : (⟪v,v⟫).re = a^2*mass*δ^5) (hc : (⟪v,f⟫).re = a^2*cost*δ^3) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, exp (-2*rate*t/δ^2)*(⟪v,v⟫).re ≤
      (⟪v,neutralFriedrichsHeat t v⟫).re := by
  have mp := mass_pos
  have rp : 0<rate := by unfold rate; positivity
  have lim : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have l₁ : Tendsto (fun x : ℝ => rate*x/δ^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (lim.const_mul rate).div_const (δ^2)
  have l₂ : Tendsto (fun x : ℝ => x*‖f‖^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using lim.mul_const (‖f‖^2)
  filter_upwards [self_mem_nhdsWithin,l₁.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    l₂.eventually (gt_mem_nhds (show 0<a^2*mass*δ^3 by positivity))] with t ht h₁ h₂
  change 0<t at ht
  have bound : ‖heatRemainder t‖ ≤ t^2/2 := neutral_heat_remainder_norm ht
  have m : |(⟪f,heatRemainder t f⟫).re| ≤ ‖f‖*((t^2/2)*‖f‖) :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_left (((heatRemainder t).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right bound (norm_nonneg _))) (norm_nonneg _)))
  rw [real_remainder,hg,hm,hc] at m
  rw [hm,show -2*rate*t/δ^2 = -2*(rate*t/δ^2) by ring]
  refine (mul_le_mul_of_nonneg_right (small_exp (by positivity) h₁.le) (by positivity)).trans ?_
  have e : (1-rate*t/δ^2)*(a^2*mass*δ^5) =
      a^2*mass*δ^5 - t*(a^2*|cost| * δ^3) - t*(a^2*mass*δ^3) := by
    unfold rate
    field_simp
    ring
  rw [e]
  have bd := mul_le_mul_of_nonneg_left (le_abs_self cost) (show 0≤t*a^2*δ^3 by positivity)
  change t*‖f‖^2 < a^2*mass*δ^3 at h₂
  linarith only [(abs_le.mp m).1,bd,mul_lt_mul_of_pos_left h₂ ht,
    show 0≤t^2*‖f‖^2 by positivity]

/-- Real tests on the prepared radius, including the entire cutoff event. -/
structure Test (δ : ℝ) where
  val : ℝ → ℝ
  meas : Measurable val
  bounds : ∀ x, val x ∈ Icc (0:ℝ) 1
  outside : ∀ x, x∉Icc δ (2*δ) → val x=0

def Matches {δ : ℝ} (g : Test δ) (v : RadialL2) :=
  (v : ℝ→ℂ) =ᵐ[radialMeasure] fun r => (↑(r^2*neutralProfile r*g.val r) : ℂ)

theorem annulus_trial :
    ∃ ρ b D : ℝ, 0<ρ ∧ 0<b ∧ 0<D ∧ ∀ δ : ℝ, 0<δ → δ≤ρ →
      ∃ (g : Test δ) (v : RadialL2), Matches g v ∧ (⟪v,v⟫).re = b*δ^5 ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, exp (-D*t/δ^2)*(⟪v,v⟫).re ≤
        (⟪v,neutralFriedrichsHeat t v⟫).re := by
  obtain ⟨hp,lim⟩ := actual_neutral_tip
  let a := neutralTipValue/2
  have ha : 0<a := half_pos hp
  obtain ⟨r,hr,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (lim.eventually (lt_mem_nhds (show a<neutralTipValue from half_lt_self hp)))
  have mp := mass_pos
  have rp : 0<rate := by unfold rate; positivity
  refine ⟨min r 1 / 3,a^2*mass,2*rate,div_pos (lt_min hr zero_lt_one) (by norm_num),by positivity,by positivity,?_⟩
  intro δ hd hu
  have hδ : 2*δ<1 := by linarith [min_le_right r 1]
  have hδ' : 2*δ<r := by linarith [min_le_left r 1]
  obtain ⟨f,v,hg,hv,hm,hc⟩ := trial_data hd hδ a
  let w := fun x => trial a δ x/(x^2*neutralProfile x)
  have zero (x : ℝ) (hx : x∉Icc δ (2*δ)) : trial a δ x=0 := by
    have hn : x/δ ∉ Icc (1:ℝ) 2 := by
      simpa only [mem_Icc,le_div_iff₀ hd,div_le_iff₀ hd,one_mul] using hx
    rw [trial,off _ hn,mul_zero]
  have low (x : ℝ) (hx : x∈Icc δ (2*δ)) : a<neutralProfile x :=
    hb (show x∈Ioo 0 r from ⟨hd.trans_le hx.1,hx.2.trans_lt hδ'⟩)
  have bound (x : ℝ) : w x ∈ Icc (0:ℝ) 1 := by
    by_cases h : x ∈ Icc δ (2*δ)
    · have hp' := ha.trans (low x h)
      have hx := hd.trans_le h.1
      have h0 : 0≤p (x/δ) := bump.nonneg
      refine ⟨div_nonneg (mul_nonneg (by positivity) h0) (by positivity),
        (div_le_one (by positivity : 0<x^2*neutralProfile x)).mpr ?_⟩
      unfold trial
      refine (mul_le_of_le_one_right (by positivity) (show p (x/δ)≤1 from bump.le_one)).trans ?_
      rw [mul_comm a]
      exact mul_le_mul (pow_le_pow_left₀ hd.le h.1 _) (low x h).le ha.le (sq_nonneg _)
    · simp [w,zero x h]
  let g : Test δ := ⟨w,(trial_cont a δ).measurable.div
    ((measurable_id.pow_const _).mul neutral_profile_normalized.1),bound,
    fun x hx => by simp [w,zero x hx]⟩
  refine ⟨g,v,?_,hm,?_⟩
  · filter_upwards [hv] with x hx
    rw [hx]
    change (trial a δ x : ℂ) = (↑(x^2*neutralProfile x*w x):ℂ)
    by_cases h : x ∈ Icc δ (2*δ)
    · have hp' := ha.trans (low x h)
      have hx' := hd.trans_le h.1
      unfold w
      rw [mul_div_cancel₀ _ (by positivity : x^2*neutralProfile x≠0)]
    · simp [w,zero x h]
  · simpa only [neg_mul] using short_heat hd ha f v hg hm hc

end UV.OpticalPairVolume.Annuli
