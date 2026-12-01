import UV.NeutralTipInstantCharge
import UV.OpticalCurrentCalibration
import UV.NeutralTipChargeRegularity
import Mathlib.Analysis.Calculus.LHopital

/-! The actual normalized neutral radial mode of the unit quartic interval
in the one-hop Maxwell integral. Its tip density and the coefficient of
the electric logarithm are obtained from the same eigenfunction. -/
noncomputable section
namespace UV.NeutralTipCharge
open MeasureTheory Set Real Filter UV.OpticalPairVolume UV.OpticalCurrentCone UV.SeamResummed UV.NeutralTipMaxwell
open scoped Topology

private theorem sinc_cos_tip :
    Tendsto (fun x : ℝ => (sin x-x*cos x)/x^3) (𝓝[>] 0) (𝓝 (1/3:ℝ)) := by
  apply HasDerivAt.lhopital_zero_right_on_Ico (b:=1) zero_lt_one (f':=fun x => x*sin x) (g':=fun x => 3*x^2)
  · intro x _
    convert (hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (hasDerivAt_cos x)) using 1
    simp
  · intro x _
    simpa using hasDerivAt_pow 3 x
  · fun_prop
  · fun_prop
  · intro x hx
    exact ne_of_gt (mul_pos (by norm_num) (sq_pos_of_pos hx.1))
  · simp
  · norm_num
  · have h := (continuous_sinc.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
    apply (show Tendsto (fun x : ℝ => sinc x / 3) (𝓝[>] 0) (𝓝 (1/3:ℝ)) by
      simpa only [sinc_zero] using h.div_const 3).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [sinc_of_ne_zero (show x≠0 from (show 0<x from hx).ne')]
    field_simp

def neutralTipValue : ℝ := (neutralFrequency^2/3)/sqrt (∫ y,y^4*regularProfile y^2 ∂interior)
def neutralChargeDensity := physicalTipDensity (fun r => (neutralProfile r:ℂ))

theorem actual_neutral_tip :
    0<neutralTipValue ∧ Tendsto neutralProfile (𝓝[>] 0) (𝓝 neutralTipValue) := by
  let k := neutralFrequency
  let N := sqrt (∫ y,y^4*regularProfile y^2 ∂interior)
  have hk : 0<k := pi_pos.trans neutral_first_regular_mode.1.1
  have hN : 0<N := by
    by_contra hn
    have hz : N=0 := le_antisymm (le_of_not_gt hn) (sqrt_nonneg _)
    have hp := neutral_profile_normalized.2.1 (1/2) (by constructor <;> norm_num)
    change 0<regularProfile (1/2)/N at hp
    simp [hz] at hp
  have changeVar : Tendsto (fun r : ℝ => k*r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using ((continuous_const.mul continuous_id).continuousAt (x:=(0:ℝ))).continuousWithinAt.tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos hk hr
  have reg : Tendsto regularProfile (𝓝[>] 0) (𝓝 (k^2/3)) := by
    have h := (sinc_cos_tip.comp changeVar).const_mul (k^2)
    rw [show k^2*(1/3)=k^2/3 by ring] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0<r := hr
    change k^2*((sin (k*r)-k*r*cos (k*r))/(k*r)^3)=(sinc (k*r)-cos (k*r))/r^2
    rw [sinc_of_ne_zero (mul_pos hk hr').ne']
    field_simp
  exact ⟨div_pos (by positivity) hN,reg.div_const N⟩

theorem neutral_density_data :
    IsProbabilityMeasure (quarticRadiusLaw neutralChargeDensity) ∧ Measurable neutralChargeDensity ∧
    (∀ r,0≤neutralChargeDensity r) ∧ (∃ B,0≤B ∧ ∀ r,0<r → |neutralChargeDensity r|≤B) ∧
    Tendsto neutralChargeDensity (𝓝[>] 0) (𝓝 (neutralTipValue^2)) := by
  obtain ⟨mp,_,_,hi,mass⟩ := neutral_profile_normalized
  have meas : Measurable neutralChargeDensity := ((Complex.measurable_ofReal.comp mp).norm.pow_const 2).indicator measurableSet_Ioc
  have nn r : 0≤neutralChargeDensity r := by by_cases h : r∈Ioc (0:ℝ) 1 <;> simp [neutralChargeDensity,physicalTipDensity,h,sq_nonneg]
  have prof (r : ℝ) : r^4*neutralChargeDensity r=(Ioc (0:ℝ) 1).indicator (fun x => x^4*neutralProfile x^2) r := by
    by_cases h : r∈Ioc (0:ℝ) 1 <;> simp [neutralChargeDensity,physicalTipDensity,h]
  have sub : Ioc (0:ℝ) 1⊆Ioi 0 := fun _ h => h.1
  have prob : IsProbabilityMeasure (quarticRadiusLaw neutralChargeDensity) := by
    apply normalized_quartic_radius (fun r _ => nn r)
    · simp_rw [prof]
      apply (integrable_indicator_iff measurableSet_Ioc).mpr
      simpa only [IntegrableOn,Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr sub,
        ←restrict_Ioo_eq_restrict_Ioc,UV.OpticalCurrentCone.interior] using hi
    · simp_rw [prof]
      rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr sub,integral_Ioc_eq_integral_Ioo]
      exact mass
  have hk : 0<neutralFrequency := pi_pos.trans neutral_first_regular_mode.1.1
  refine ⟨prob,meas,nn,⟨neutralTipValue^2,sq_nonneg _,?_⟩,?_⟩
  · intro r hr
    by_cases h : r∈Ioc (0:ℝ) 1
    · simp only [neutralChargeDensity,physicalTipDensity,indicator_of_mem h,Complex.norm_real,Real.norm_eq_abs,sq_abs,abs_of_nonneg (sq_nonneg (neutralProfile r))]
      apply (sq_le_sq).mpr
      rw [neutralProfile,abs_div,abs_of_nonneg (sqrt_nonneg _),abs_of_pos actual_neutral_tip.1]
      exact div_le_div_of_nonneg_right (regular_neutral_bound hk hr) (sqrt_nonneg _)
    · simpa only [neutralChargeDensity,physicalTipDensity,indicator_of_notMem h,abs_zero] using sq_nonneg neutralTipValue
  · apply (actual_neutral_tip.2.pow 2).congr'
    filter_upwards [Ioo_mem_nhdsGT (a:=(0:ℝ)) (b:=1) zero_lt_one] with r hr
    simp [neutralChargeDensity,physicalTipDensity,show r∈Ioc (0:ℝ) 1 from ⟨hr.1,hr.2.le⟩]

/-- Sharp signed electric regularity for the manuscript's explicit neutral
ground radial profile, lifted heat step and transverse Maxwell variance.
The hopping prefactor divides out only on its nonzero chart. -/
theorem neutral_ground_instantaneous_orders {d κ g : ℝ} (hd : 0<d) (hk : 0<κ) (hg : g≠0) :
    let μ := (quarticRadiusLaw neutralChargeDensity).prod (heatStepLaw κ)
    let A := cubicChord d
    let I := fun e => instantaneousHoppingForm (fun _ => d) ((2*π/d)^3) κ e g (fun r => (neutralProfile r:ℂ))/g
    let D := chordConstant κ (neutralTipValue^2)
    ContDiff ℝ 19 I ∧ (¬ DifferentiableAt ℝ (iteratedDeriv 19 I) 0) ∧
    Tendsto (fun e : ℝ => (I e-chargeMomentPolynomial μ A (e^2))/(e^20*log (1/e^2)))
      (𝓝[>] 0) (𝓝 (D/(Nat.factorial 9:ℝ))) := by
  intro μ A I D
  obtain ⟨hμ,mρ,nn,⟨B,hB,bd⟩,tip⟩ := neutral_density_data
  letI := hμ
  letI : IsProbabilityMeasure (quarticRadiusLaw (physicalTipDensity fun r => (neutralProfile r:ℂ))) := hμ
  letI := heat_step_probability hk
  have ma : Measurable A := heat_chord_measurable hd (by positivity)
  obtain ⟨_,_,hn,_,_,_⟩ := heat_chord_bounds hd
  have pos (y) : 0≤A y := hn y.1 y.2
  have hp : 0<D := by
    dsimp [D,chordConstant]
    have hv := actual_neutral_tip.1
    positivity
  have tail := cubic_chord_tail hd hk mρ (fun r _ => nn r) hB bd tip
  have read (e) : I e=∫ y,exp (-(e^2*A y)) ∂μ := by
    have eq := instantaneous_form_laplace hd hk (fun r => (neutralProfile r:ℂ))
      (Complex.measurable_ofReal.comp neutral_profile_normalized.1) g e
    change instantaneousHoppingForm _ _ _ _ _ _ / g = _
    rw [eq,mul_div_cancel_left₀ _ hg]
    rfl
  have logu := charge_log_coefficient μ ma pos tail
  have sq : Tendsto (fun e : ℝ => e^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using ((continuous_id.pow 2).continuousAt (x:=(0:ℝ))).continuousWithinAt.tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin] with e he
    exact sq_pos_of_pos (show (0:ℝ)<e from he)
  rw [funext read]
  refine ⟨signed_charge_regular_from_tail μ ma pos tail,signed_charge_no_twentieth_derivative μ ma pos hp tail,?_⟩
  have lim := logu.comp sq
  change Tendsto (fun e : ℝ => ((∫ y,exp (-(e^2*A y)) ∂μ)-chargeMomentPolynomial μ A (e^2))/((e^2)^10*log (1/e^2))) _ _ at lim
  simpa only [←pow_mul,show 2*10=20 by decide] using lim

end UV.NeutralTipCharge
